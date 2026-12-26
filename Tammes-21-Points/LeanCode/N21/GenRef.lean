import Tammes.MainHull

/-! # The triangulations of the hull of the reference with 21 points (written by work/C/genw/leftw.py from the table of N21/Statement.lean)

Flat faces with four points: []. The triangles are positively oriented. -/

namespace N21
open Tammes

def faces : List (Triple 21) := [(0, 3, 15), (0, 4, 3), (0, 7, 4), (0, 14, 7), (0, 15, 14), (1, 5, 17), (1, 8, 5), (1, 9, 20), (1, 17, 9), (1, 20, 8), (2, 9, 12), (2, 11, 20), (2, 12, 16), (2, 16, 19), (2, 19, 11), (2, 20, 9), (3, 4, 17), (3, 5, 15), (3, 17, 5), (4, 6, 17), (4, 7, 10), (4, 10, 6), (5, 8, 15), (6, 9, 17), (6, 10, 12), (6, 12, 9), (7, 14, 18), (7, 18, 10), (8, 11, 13), (8, 13, 15), (8, 20, 11), (10, 16, 12), (10, 18, 16), (11, 19, 13), (13, 14, 15), (13, 19, 14), (14, 19, 18), (16, 18, 19)]

end N21
