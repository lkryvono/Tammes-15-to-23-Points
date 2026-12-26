import Tammes.MainHull

/-! # The triangulations of the hull of the reference with 22 points (written by work/C/genw/leftw.py from the table of N22/Statement.lean)

Flat faces with four points: []. The triangles are positively oriented. -/

namespace N22
open Tammes

def faces : List (Triple 22) := [(0, 4, 10), (0, 10, 18), (0, 17, 20), (0, 18, 17), (0, 19, 4), (0, 20, 19), (1, 6, 17), (1, 14, 21), (1, 17, 18), (1, 18, 14), (1, 21, 6), (2, 6, 21), (2, 7, 6), (2, 9, 11), (2, 11, 7), (2, 21, 9), (3, 6, 7), (3, 7, 8), (3, 8, 20), (3, 17, 6), (3, 20, 17), (4, 13, 10), (4, 15, 13), (4, 19, 15), (5, 9, 21), (5, 10, 13), (5, 12, 9), (5, 13, 12), (5, 14, 10), (5, 21, 14), (7, 11, 16), (7, 16, 8), (8, 16, 19), (8, 19, 20), (9, 12, 11), (10, 14, 18), (11, 12, 16), (12, 13, 15), (12, 15, 16), (15, 19, 16)]

end N22
