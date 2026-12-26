import Tammes.MainHull

/-! # The triangulations of the hull of the reference with 23 points (written by work/C/genw/leftw.py from the table of N23/Statement.lean)

Flat faces with four points: []. The triangles are positively oriented. -/

namespace N23
open Tammes

def faces : List (Triple 23) := [(0, 7, 13), (0, 11, 18), (0, 13, 19), (0, 18, 7), (0, 19, 11), (1, 2, 14), (1, 9, 2), (1, 14, 17), (1, 15, 21), (1, 17, 15), (1, 21, 9), (2, 7, 14), (2, 9, 13), (2, 13, 7), (3, 4, 17), (3, 6, 18), (3, 10, 20), (3, 17, 6), (3, 18, 10), (3, 20, 4), (4, 8, 15), (4, 15, 17), (4, 20, 8), (5, 10, 11), (5, 11, 22), (5, 12, 20), (5, 20, 10), (5, 22, 12), (6, 7, 18), (6, 14, 7), (6, 17, 14), (8, 12, 16), (8, 16, 21), (8, 20, 12), (8, 21, 15), (9, 16, 13), (9, 21, 16), (10, 18, 11), (11, 19, 22), (12, 22, 16), (13, 16, 22), (13, 22, 19)]

end N23
