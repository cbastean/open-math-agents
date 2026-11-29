import HotMain0007
import HotMain0008
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s890 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,1048447,1015423,786431,131071,9343,3061,103], 137, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [306151423,1048573,1048447,1015423,786431,131071,3061,103], 152, 306151423⟩]
    (all_cons_true s889 rfl) (by decide +kernel)

theorem s895 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1048573,1048447,1015423,131071,9343,3061,103], 119, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1048573,1015423,131071,9343,3061,103], 120, 2096893⟩]
    (all_cons_true s894 rfl) (by decide +kernel)

theorem s899 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [896927,524287,131071,8191,7933,3061,103], 109, 896927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1015423,896927,524287,131071,8191,3061,103], 116, 1015423⟩]
    (all_cons_true s898 rfl) (by decide +kernel)

theorem s903 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,262111,131071,9343,7933,3061,103], 109, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,524287,262111,9343,7933,3061,103], 114, 4194271⟩]
    (all_cons_true s902 rfl) (by decide +kernel)

theorem s908 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [210943,9343,8191,7933,3061], 79, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,210943,9343,7933,3061], 84, 262111⟩]
    (all_cons_true s907 rfl) (by decide +kernel)

theorem s912 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [13183,8191,7933,3061,73], 68, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [63463,13183,8191,3061,73], 71, 63463⟩]
    (all_cons_true s911 rfl) (by decide +kernel)

theorem s917 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,210943,131071,126943,16381,6143,3061,73], 124, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1572607,524287,210943,131071,126943,16381,3061,73], 132, 1572607⟩]
    (all_cons_true s916 rfl) (by decide +kernel)

theorem s924 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [13183,8191,6143,3967,3061,73], 78, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,13183,8191,6143,3967,3061,73], 95, 131071⟩]
    (all_cons_true s923 rfl) (by decide +kernel)

theorem s928 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [8191,3967,3061,103,73], 60, 8191⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [9343,8191,3967,3061,103], 67, 9343⟩]
    (all_cons_true s927 rfl) (by decide +kernel)

theorem s932 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,24481,8191,4943,73,31], 96, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,524287,131071,24481,4943,73,31], 103, 1048447⟩]
    (all_cons_true s931 rfl) (by decide +kernel)

theorem s936 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,79087,63487,12241,8191,73], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,79087,63487,12241,8191], 102, 149503⟩]
    (all_cons_true s935 rfl) (by decide +kernel)

theorem s940 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [79087,12241,8191,73,31], 63, 79087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [97927,79087,8191,73,31], 66, 97927⟩]
    (all_cons_true s939 rfl) (by decide +kernel)

theorem s944 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,79087,9343,8191,6121,31], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,131071,79087,9343,8191,6121], 99, 253951⟩, ⟨0, [379501,131071,79087,9343,8191], 87, 379501⟩]
    (all_cons_true s942 (all_cons_true s943 rfl)) (by decide +kernel)

theorem s952 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6143,3967,1531,103,73], 57, 6143⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [7933,6143,1531,103,73], 58, 7933⟩]
    (all_cons_true s951 rfl) (by decide +kernel)

theorem s957 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [519962623,1685503,1048573,1048447,131071,383,73], 132, 519962623⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [984333751,519962623,1048573,1048447,131071,383], 135, 984333751⟩, ⟨1, [612366631,519962623,1685503,1048447,131071,383], 135, 612366631⟩]
    (all_cons_true s955 (all_cons_true s956 rfl)) (by decide +kernel)

theorem s962 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [38273023,16248823,1048573,1048447,131071,823,383], 135, 38273023⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,38273023,16248823,1048573,1048447,823,383], 144, 67108351⟩]
    (all_cons_true s961 rfl) (by decide +kernel)

theorem s968 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2096893,1048573,131071,3967,823,383,73], 105, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [25100287,2096893,1048573,131071,3967,823,73], 121, 25100287⟩, ⟨0, [12581357,1048573,131071,3967,823,383,73], 106, 12581357⟩]
    (all_cons_true s966 (all_cons_true s967 rfl)) (by decide +kernel)

theorem s970 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,1048573,1048447,3967,823,383,73], 109, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6291437,4194271,1048447,3967,823,383,73], 110, 6291437⟩]
    (all_cons_true s969 rfl) (by decide +kernel)

theorem s974 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,1685503,1568767,1048447,524287,3967,73], 131, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4194271,1685503,1568767,1048447,3967,73], 136, 16777183⟩, ⟨1, [33554167,1685503,1568767,1048447,524287,3967,73], 134, 33554167⟩]
    (all_cons_true s972 (all_cons_true s973 rfl)) (by decide +kernel)

theorem s978 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2096893,1568767,524287,3967,823,73], 121, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [6529681,4194271,2096893,1568767,524287,73], 122, 6529681⟩, ⟨1, [16777183,4194271,2096893,1568767,3967,823,73], 126, 16777183⟩]
    (all_cons_true s976 (all_cons_true s977 rfl)) (by decide +kernel)

theorem s981 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2031103,1568767,1048447,524287,131071,823,73], 124, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,2031103,1568767,1048447,524287,823,73], 129, 4194271⟩]
    (all_cons_true s980 rfl) (by decide +kernel)

theorem s985 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2031103,1685503,1048447,524287,383,73], 128, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [10113017,4194271,2031103,1048447,524287,383,73], 129, 10113017⟩, ⟨1, [16248823,4194271,1685503,1048447,524287,383,73], 131, 16248823⟩]
    (all_cons_true s983 (all_cons_true s984 rfl)) (by decide +kernel)

theorem s991 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2096893,1685503,524287,3967,383,73], 120, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [10113017,4194271,2096893,524287,3967,383,73], 121, 10113017⟩, ⟨1, [7157503,4194271,2096893,1685503,524287,3967], 128, 7157503⟩, ⟨1, [16777183,4194271,2096893,1685503,3967,383,73], 125, 16777183⟩]
    (all_cons_true s988 (all_cons_true s989 (all_cons_true s990 rfl))) (by decide +kernel)

theorem s995 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2096893,2031103,524287,823,383,73], 118, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7157503,4194271,2096893,2031103,524287,823], 126, 7157503⟩]
    (all_cons_true s994 rfl) (by decide +kernel)

theorem s1000 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [33554167,1048573,786431,8191,3967,823,383,73], 123, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [200777791,33554167,1048573,786431,3967,823,73], 129, 200777791⟩]
    (all_cons_true s999 rfl) (by decide +kernel)

theorem s1004 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,786431,524287,131071,3967,823,383,73], 121, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,1048447,786431,524287,3967,823,383,73], 126, 4194271⟩]
    (all_cons_true s1003 rfl) (by decide +kernel)

theorem s1006 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1568767,786431,524287,131071,8191,3967,823,73], 126, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2031103,1568767,786431,524287,131071,8191,823,73], 135, 2031103⟩]
    (all_cons_true s1005 rfl) (by decide +kernel)

theorem s1008 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1685503,786431,524287,131071,8191,3967,383,73], 125, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2031103,1685503,786431,524287,131071,8191,383,73], 134, 2031103⟩]
    (all_cons_true s1007 rfl) (by decide +kernel)

theorem s1011 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,1685503,1568767,1048573,8191,3967,73], 125, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,1685503,1568767,1048573,8191,3967,73], 128, 33554167⟩]
    (all_cons_true s1010 rfl) (by decide +kernel)

theorem s1015 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,2031103,1685503,1048573,8191,383,73], 122, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [10113017,4194271,2031103,1048573,8191,383,73], 123, 10113017⟩]
    (all_cons_true s1014 rfl) (by decide +kernel)

theorem s1020 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [720947,524287,131071,8191,3967,383], 98, 720947⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,720947,524287,131071,3967,383], 105, 1048447⟩]
    (all_cons_true s1019 rfl) (by decide +kernel)

theorem s1024 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [2031103,262111,131071,823,383,73], 91, 2031103⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16248823,262111,131071,823,383,73], 94, 16248823⟩]
    (all_cons_true s1023 rfl) (by decide +kernel)

theorem s1026 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1685503,262111,131071,3967,383,73], 93, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [519962623,1685503,262111,131071,383,73], 110, 519962623⟩]
    (all_cons_true s1025 rfl) (by decide +kernel)

theorem s1032 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1685503,1048447,524287,126943,383,73], 102, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1685503,524287,126943,383,73], 103, 2096893⟩]
    (all_cons_true s1031 rfl) (by decide +kernel)

theorem s1039 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,149503,3967,823,383], 97, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,149503,3967,823,383], 98, 1048573⟩]
    (all_cons_true s1038 rfl) (by decide +kernel)

theorem s1043 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,120157,8191,3967,383], 80, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,524287,120157,3967,383], 87, 1048447⟩]
    (all_cons_true s1042 rfl) (by decide +kernel)

theorem s1046 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,3967,823,383,73], 65, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,3967,823,383,73], 66, 524221⟩]
    (all_cons_true s1045 rfl) (by decide +kernel)

theorem s1050 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [7933,823,383,73], 48, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,7933,823,383,73], 65, 131071⟩]
    (all_cons_true s1049 rfl) (by decide +kernel)

theorem s1054 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [47491,16381,6143,823,73], 67, 47491⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,47491,16381,6143,823,73], 84, 131071⟩]
    (all_cons_true s1053 rfl) (by decide +kernel)

theorem s1058 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [24571,8191,823,383,73,31], 66, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63487,24571,8191,823,383,73], 77, 63487⟩]
    (all_cons_true s1057 rfl) (by decide +kernel)

end SevenSegments
