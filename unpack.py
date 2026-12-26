#!/usr/bin/env python3
"""Unpack the data modules of the certificates and compare all Lean modules with the manifests.

    python3 unpack.py              unpack the archives of all cases, then check all modules
    python3 unpack.py 17           only the case of 17 points (and the cases that its proof uses)
    python3 unpack.py --check      only check the modules; also with a list of cases
    python3 unpack.py --clean      remove the unpacked modules again; also with a list of cases

The data modules of the case N are stored in the archives Tammes-N-Points/Certificates/*.tar.xz. Lean needs them
as .lean files in Tammes-N-Points/LeanCode/N<N>, and this program writes these files. The file
Tammes-N-Points/Certificates/MANIFEST.sha256 holds the SHA-256 of every module of the case, of a data module in its
unpacked form, and LeanCode/MANIFEST.sha256 holds those of the common library, both in the format of sha256sum.
The program needs Python 3 and its standard library only.
"""
import argparse
import glob
import hashlib
import os
import re
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
USES = {15: [16], 19: [20], 21: [22]}  # the proof for the first number of points uses the theorems for the others


def folder(n):
    return os.path.join(ROOT, "Tammes-%d-Points" % n)


def manifest(path):
    entries = {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            entries[name] = digest
    return entries


def digest_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def unpack(job):
    """Write the modules of one archive; a module that is there with the right digest is kept."""
    n, archive, clean = job
    entries = manifest(os.path.join(folder(n), "Certificates", "MANIFEST.sha256"))
    target, bad, count = os.path.join(folder(n), "LeanCode", "N%d" % n), [], 0
    with tarfile.open(archive, "r:xz") as tar:
        for member in tar:
            digest = entries.get("LeanCode/N%d/%s" % (n, member.name))
            if digest is None or not member.isfile():
                bad.append("%s: %s is not in the manifest" % (archive, member.name))
                continue
            path = os.path.join(target, member.name)
            if clean:
                if os.path.exists(path):
                    os.remove(path)
                    count += 1
                continue
            if os.path.exists(path) and digest_of(path) == digest:
                continue
            data = tar.extractfile(member).read()
            if hashlib.sha256(data).hexdigest() != digest:
                bad.append("%s: %s differs from the manifest" % (archive, member.name))
                continue
            with open(path + ".part", "wb") as f:
                f.write(data)
            os.replace(path + ".part", path)
            count += 1
    return count, bad


def check(job):
    path, digest = job
    if not os.path.exists(path):
        return "missing: " + os.path.relpath(path, ROOT)
    if digest_of(path) != digest:
        return "differs from the manifest: " + os.path.relpath(path, ROOT)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cases", nargs="*", type=int, metavar="N", help="numbers of points (default: all cases)")
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifests")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="number of processes")
    args = parser.parse_args()
    there = sorted(int(re.search(r"Tammes-(\d+)-Points$", p).group(1)) for p in glob.glob(os.path.join(ROOT, "Tammes-*-Points")))
    unknown = [n for n in args.cases if n not in there]
    if unknown:
        sys.exit("This repository has the cases %s." % ", ".join(map(str, there)))
    cases = set(args.cases or there)
    if not args.clean:
        cases |= {m for n in cases for m in USES.get(n, [])}
    cases = sorted(cases)
    print("Cases: %s." % ", ".join(map(str, cases)))
    errors = []
    with ProcessPoolExecutor(args.jobs) as pool:
        if not args.check:
            archives = [(n, a, args.clean) for n in cases for a in glob.glob(os.path.join(folder(n), "Certificates", "*.tar.xz"))]
            archives.sort(key=lambda job: -os.path.getsize(job[1]))
            total = 0
            for count, bad in pool.map(unpack, archives):
                total += count
                errors += bad
            print("%d modules %s %d archives." % (total, "removed, listed in" if args.clean else "written from", len(archives)))
        if not args.clean:
            jobs = [(os.path.join(ROOT, "LeanCode", name), digest) for name, digest in manifest(os.path.join(ROOT, "LeanCode", "MANIFEST.sha256")).items()]
            for n in cases:
                jobs += [(os.path.join(folder(n), name), digest) for name, digest in manifest(os.path.join(folder(n), "Certificates", "MANIFEST.sha256")).items()]
            errors += [e for e in pool.map(check, jobs, chunksize=16) if e]
            if not errors:
                print("All %d modules agree with the manifests." % len(jobs))
    for e in errors[:20]:
        print(e, file=sys.stderr)
    if errors:
        sys.exit("%d errors." % len(errors))


if __name__ == "__main__":
    main()
