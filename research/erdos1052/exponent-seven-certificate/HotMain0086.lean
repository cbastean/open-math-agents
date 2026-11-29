import HotMain0006
import HotMain0007
import HotMain0011
import HotMain0015
import HotMain0019
import HotMain0024
import HotMain0026
import HotMain0028
import HotMain0032
import HotMain0033
import HotMain0036
import HotMain0038
import HotMain0042
import HotMain0047
import HotMain0051
import HotMain0055
import HotMain0056
import HotMain0057
import HotMain0058
import HotMain0060
import HotMain0061
import HotMain0064
import HotMain0065
import HotMain0066
import HotMain0067
import HotMain0069
import HotMain0071
import HotMain0076
import HotMain0078
import HotMain0080
import HotMain0082
import HotMain0084
import HotMain0085
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s129 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [388111,253951,131071,16381,1663,73], 95, 388111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [507901,388111,131071,16381,1663,73], 96, 507901⟩, ⟨0, [393143,388111,253951,131071,1663,73], 98, 393143⟩, ⟨1, [524287,388111,253951,131071,16381,1663,73], 114, 524287⟩]
    (all_cons_true s121 (all_cons_true s126 (all_cons_true s128 rfl))) (by decide +kernel)

theorem s288 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9343,8191,6143,3967,191,127,13], 78, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [9931,9343,8191,6143,3967,127], 80, 9931⟩]
    (all_cons_true s287 rfl) (by decide +kernel)

theorem s341 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [7933,6143,191,127,73,13], 59, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7933,6143,191,127,73,13], 72, 8191⟩]
    (all_cons_true s340 rfl) (by decide +kernel)

theorem s424 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [26407,24571,9343,8191,191,31], 77, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,24571,9343,8191,191,31], 78, 52813⟩]
    (all_cons_true s423 rfl) (by decide +kernel)

theorem s518 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,1663,743,127,73], 54, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,1663,743,127,73], 55, 6121⟩]
    (all_cons_true s517 rfl) (by decide +kernel)

theorem s569 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3301,3061,2971,73], 50, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6121,3301,2971,73], 51, 6121⟩]
    (all_cons_true s568 rfl) (by decide +kernel)

theorem s607 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,1523,991,73,13], 50, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,1523,991,73,13], 51, 3061⟩, ⟨0, [1663,1531,1523,991,73], 57, 1663⟩]
    (all_cons_true s595 (all_cons_true s606 rfl)) (by decide +kernel)

theorem s628 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [6121,1663,991,127,73], 57, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6121,1663,991,127,73], 68, 6143⟩]
    (all_cons_true s627 rfl) (by decide +kernel)

theorem s662 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3061,1663,761,73,31], 52, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3967,3061,1663,761,73], 59, 3967⟩, ⟨0, [6121,1663,761,73,31], 53, 6121⟩]
    (all_cons_true s655 (all_cons_true s661 rfl)) (by decide +kernel)

theorem s788 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,8191,6143,103,73,31], 66, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,12241,8191,6143,73,31], 73, 13183⟩, ⟨0, [16381,12241,6143,103,73,31], 67, 16381⟩, ⟨0, [24481,8191,6143,103,73,31], 67, 24481⟩, ⟨0, [24571,12241,8191,103,73,31], 68, 24571⟩]
    (all_cons_true s734 (all_cons_true s764 (all_cons_true s776 (all_cons_true s787 rfl)))) (by decide +kernel)

theorem s830 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [8191,6121,103,73,31], 54, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9343,8191,6121,103,31], 61, 9343⟩, ⟨1, [12241,8191,103,73,31], 55, 12241⟩]
    (all_cons_true s828 (all_cons_true s829 rfl)) (by decide +kernel)

theorem s930 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [3967,3061,103,73], 47, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6121,3967,103,73], 48, 6121⟩, ⟨1, [7933,3061,103,73], 48, 7933⟩, ⟨0, [6143,3967,3061,103,73], 58, 6143⟩, ⟨1, [8191,3967,3061,103,73], 60, 8191⟩, ⟨0, [4943,3967,3061,73], 51, 4943⟩]
    (all_cons_true s888 (all_cons_true s915 (all_cons_true s926 (all_cons_true s928 (all_cons_true s929 rfl))))) (by decide +kernel)

theorem s1066 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [823,383,73,31], 40, 823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3967,823,383,73], 47, 3967⟩, ⟨0, [6143,823,383,73,31], 51, 6143⟩, ⟨0, [4937,383,73,31], 41, 4937⟩, ⟨1, [8191,823,383,73,31], 53, 8191⟩]
    (all_cons_true s1052 (all_cons_true s1060 (all_cons_true s1063 (all_cons_true s1065 rfl)))) (by decide +kernel)

theorem s1159 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [30781,8191,1951,383,127], 65, 30781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [61561,8191,1951,383,127], 66, 61561⟩, ⟨1, [98047,30781,8191,1951,127], 73, 98047⟩, ⟨0, [48767,30781,8191,1951,383], 72, 48767⟩, ⟨1, [131071,30781,8191,1951,383,127], 82, 131071⟩]
    (all_cons_true s1146 (all_cons_true s1151 (all_cons_true s1156 (all_cons_true s1158 rfl)))) (by decide +kernel)

theorem s1379 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,37591,8191,1663,383,61], 81, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,37591,1663,383,61], 86, 262111⟩, ⟨1, [499711,131071,37591,8191,1663,383], 94, 499711⟩, ⟨0, [374783,131071,37591,8191,1663,383], 92, 374783⟩, ⟨1, [524287,131071,37591,8191,1663,383,61], 100, 524287⟩, ⟨0, [196583,131071,37591,1663,383,61], 84, 196583⟩]
    (all_cons_true s1343 (all_cons_true s1364 (all_cons_true s1370 (all_cons_true s1377 (all_cons_true s1378 rfl))))) (by decide +kernel)

theorem s1613 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [5843,1663,127,37], 46, 5843⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,5843,1663,127,37], 57, 6143⟩]
    (all_cons_true s1612 rfl) (by decide +kernel)

theorem s1796 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,24571,8191,823,61,37], 76, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,131071,24571,8191,823,61,37], 95, 524287⟩, ⟨1, [499711,131071,24571,8191,823,37], 89, 499711⟩, ⟨1, [262111,131071,24571,823,61,37], 81, 262111⟩, ⟨0, [374783,131071,24571,8191,823,37], 87, 374783⟩, ⟨1, [786271,131071,8191,823,61,37], 81, 786271⟩, ⟨0, [196583,131071,24571,823,61,37], 79, 196583⟩, ⟨0, [365411,131071,24571,8191,61], 78, 365411⟩]
    (all_cons_true s1769 (all_cons_true s1782 (all_cons_true s1788 (all_cons_true s1791 (all_cons_true s1793 (all_cons_true s1794 (all_cons_true s1795 rfl))))))) (by decide +kernel)

theorem s1919 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15391,12241,8191,991,751], 69, 15391⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [30781,12241,8191,991,751], 70, 30781⟩, ⟨0, [24481,15391,8191,991,751], 70, 24481⟩]
    (all_cons_true s1912 (all_cons_true s1918 rfl)) (by decide +kernel)

theorem s1956 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3967,3061,1663,751,37], 58, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,3967,3061,1663,37], 61, 6007⟩]
    (all_cons_true s1955 rfl) (by decide +kernel)

theorem s2014 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [7927,7621,1531,191,127], 60, 7927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,7927,7621,1531,191,127], 73, 8191⟩]
    (all_cons_true s2013 rfl) (by decide +kernel)

theorem s2107 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [115931,8191,1663,751,127,61], 72, 115931⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,115931,8191,1663,751,127,61], 89, 131071⟩]
    (all_cons_true s2106 rfl) (by decide +kernel)

theorem s2232 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [6143,4831,1951,751,127,13], 65, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6143,4831,1951,751,127,13], 78, 8191⟩, ⟨0, [9661,6143,1951,751,127,13], 66, 9661⟩]
    (all_cons_true s2229 (all_cons_true s2231 rfl)) (by decide +kernel)

theorem s2250 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [8191,6007,4831,1951,127,13], 70, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [48767,8191,6007,4831,1951,13], 77, 48767⟩, ⟨0, [39623,8191,6007,4831,1951], 73, 39623⟩, ⟨1, [131071,8191,6007,4831,1951,127,13], 87, 131071⟩]
    (all_cons_true s2242 (all_cons_true s2248 (all_cons_true s2249 rfl))) (by decide +kernel)

theorem s2293 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [3301,1951,751,151], 50, 3301⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [8191,3301,1951,751,151], 63, 8191⟩, ⟨1, [6007,3301,1951,151], 53, 6007⟩, ⟨0, [6143,3301,1951,751,151], 61, 6143⟩]
    (all_cons_true s2288 (all_cons_true s2291 (all_cons_true s2292 rfl))) (by decide +kernel)

theorem s2334 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [6007,4831,3301,61], 53, 6007⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,6007,4831,3301,61], 64, 6143⟩]
    (all_cons_true s2333 rfl) (by decide +kernel)

theorem s2349 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3301,1811,751,61], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [26407,8191,1811,751,61], 63, 26407⟩]
    (all_cons_true s2348 rfl) (by decide +kernel)

theorem s2492 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [563,151,127,61,13], 42, 563⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4831,563,127,61,13], 47, 4831⟩, ⟨0, [1663,563,151,127,61], 49, 1663⟩, ⟨0, [3301,563,151,61], 43, 3301⟩, ⟨0, [2251,151,127,61,13], 44, 2251⟩]
    (all_cons_true s2469 (all_cons_true s2479 (all_cons_true s2486 (all_cons_true s2491 rfl)))) (by decide +kernel)

theorem s2510 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,151,61,47,13], 42, 1523⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1663,1523,151,61,47], 49, 1663⟩]
    (all_cons_true s2509 rfl) (by decide +kernel)

theorem s2588 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,524287,131071,19423,1663,751,191,127,61], 120, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,131071,19423,1663,751,191,127,61], 121, 1048573⟩]
    (all_cons_true s2587 rfl) (by decide +kernel)

theorem s2676 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15607,8191,751,607,191,127,13], 73, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,15607,8191,751,191,127,13], 78, 19423⟩, ⟨0, [16381,15607,751,607,191,127,13], 74, 16381⟩]
    (all_cons_true s2671 (all_cons_true s2675 rfl)) (by decide +kernel)

theorem s2755 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [6121,751,607,487,127,13], 60, 6121⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6121,751,607,487,127,13], 73, 8191⟩, ⟨0, [12241,751,607,487,127,13], 61, 12241⟩]
    (all_cons_true s2734 (all_cons_true s2754 rfl)) (by decide +kernel)

theorem s2845 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [15607,12241,8191,1663,1213,751,127], 87, 15607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [24481,15607,8191,1663,1213,751,127], 88, 24481⟩]
    (all_cons_true s2844 rfl) (by decide +kernel)

theorem s2956 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [12241,8191,6007,607,103,61], 70, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [19423,12241,8191,6007,103,61], 75, 19423⟩, ⟨0, [16381,12241,6007,607,103,61], 71, 16381⟩, ⟨0, [24481,8191,6007,607,103,61], 71, 24481⟩]
    (all_cons_true s2947 (all_cons_true s2954 (all_cons_true s2955 rfl))) (by decide +kernel)

theorem s2998 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [8191,6007,1951,1531,607,103], 72, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [15607,8191,6007,1531,607,103], 75, 15607⟩, ⟨0, [16381,6007,1951,1531,607,103], 73, 16381⟩]
    (all_cons_true s2985 (all_cons_true s2997 rfl)) (by decide +kernel)

theorem s3101 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1531,751,487,103,19], 49, 1531⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3061,751,487,103,19], 50, 3061⟩]
    (all_cons_true s3100 rfl) (by decide +kernel)

theorem s3135 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [3061,1951,823,751,19], 55, 3061⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6007,3061,1951,823,19], 58, 6007⟩, ⟨0, [6121,1951,823,751,19], 56, 6121⟩]
    (all_cons_true s3126 (all_cons_true s3134 rfl)) (by decide +kernel)

theorem s3200 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨1, [151,103,61,47], 36, 151⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4831,103,61,47], 41, 4831⟩, ⟨0, [2927,151,103,47], 40, 2927⟩, ⟨1, [1951,151,103,47], 41, 1951⟩, ⟨0, [1811,103,61,47], 38, 1811⟩, ⟨0, [3623,103,61,47], 39, 3623⟩]
    (all_cons_true s3193 (all_cons_true s3195 (all_cons_true s3197 (all_cons_true s3198 (all_cons_true s3199 rfl))))) (by decide +kernel)

theorem s3218 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [227,103,61,47], 35, 227⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [751,227,103,61], 39, 751⟩]
    (all_cons_true s3217 rfl) (by decide +kernel)

theorem s3328 : ShapeChecker.valid (HotList128.window) (fun _ => true) 33 ⟨0, [103,79,61,17], 32, 103⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [157,103,61,17], 33, 157⟩, ⟨0, [127,103,79,61,17], 39, 127⟩]
    (all_cons_true s3310 (all_cons_true s3327 rfl)) (by decide +kernel)

theorem s3341 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨0, [157,127,61,17,13], 37, 157⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [313,127,61,17,13], 38, 313⟩]
    (all_cons_true s3340 rfl) (by decide +kernel)

end SevenSegments
