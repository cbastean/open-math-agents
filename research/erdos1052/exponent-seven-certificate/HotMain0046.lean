import HotMain0005
import HotMain0006
import HotMain0007
import HotMain0030
import HotMain0031
import HotMain0032
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s675 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,63487,16381,383,311,127,73], 105, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,63487,16381,383,311,127,73], 110, 4194271⟩]
    (all_cons_true s674 rfl) (by decide +kernel)

theorem s685 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [18541,8191,383,311,31], 58, 18541⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [47491,18541,8191,311], 60, 47491⟩, ⟨0, [63487,18541,8191,383,311], 69, 63487⟩]
    (all_cons_true s683 (all_cons_true s684 rfl)) (by decide +kernel)

theorem s692 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [16777183,8126431,2096893,131071,13183,12241,6143,73], 140, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [30795487,16777183,8126431,2096893,131071,12241,6143], 145, 30795487⟩]
    (all_cons_true s691 rfl) (by decide +kernel)

theorem s712 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1572607,1048447,783421,524287,131071,13183,73,31], 130, 1572607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,1572607,1048447,524287,131071,13183,73,31], 133, 6267367⟩]
    (all_cons_true s711 rfl) (by decide +kernel)

theorem s716 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1048573,783421,131071,13183,8191,6143,73,31], 116, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1572607,1048573,783421,131071,13183,8191,73,31], 124, 1572607⟩]
    (all_cons_true s715 rfl) (by decide +kernel)

theorem s723 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,131071,13183,12241,6143,73,31], 95, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,13183,12241,6143,73,31], 114, 524287⟩]
    (all_cons_true s722 rfl) (by decide +kernel)

theorem s729 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [149503,13183,12241,8191,6143,31], 84, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,149503,13183,12241,8191,6143], 97, 253951⟩, ⟨0, [262111,149503,13183,12241,6143,31], 89, 262111⟩]
    (all_cons_true s727 (all_cons_true s728 rfl)) (by decide +kernel)

theorem s732 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [253951,13183,12241,8191,6143,73], 86, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,253951,13183,12241,6143,73], 91, 262111⟩]
    (all_cons_true s731 rfl) (by decide +kernel)

theorem s737 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,1048573,253951,210943,97927,16381,6143,73], 136, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8126431,4194271,1048573,210943,97927,16381,6143,73], 141, 8126431⟩]
    (all_cons_true s736 rfl) (by decide +kernel)

theorem s744 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [240607,131071,97927,16381,6143,31], 92, 240607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [253951,240607,131071,97927,16381,6143], 105, 253951⟩]
    (all_cons_true s743 rfl) (by decide +kernel)

theorem s749 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1572607,783421,524287,131071,63487,16381,103,73], 128, 1572607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,1572607,524287,131071,63487,16381,103,73], 131, 6267367⟩]
    (all_cons_true s748 rfl) (by decide +kernel)

theorem s758 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,391711,253951,210943,149503,131071,16381,6143], 143, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [783421,524287,253951,210943,149503,131071,16381,6143], 144, 783421⟩]
    (all_cons_true s757 rfl) (by decide +kernel)

theorem s768 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [253951,24571,24481,8191,103,73], 82, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,24571,24481,8191,103,73], 101, 524287⟩, ⟨0, [507901,24571,24481,8191,103,73], 83, 507901⟩]
    (all_cons_true s766 (all_cons_true s767 rfl)) (by decide +kernel)

theorem s781 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [63487,24571,12241,8191,103,73], 79, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63487,24571,12241,8191,103,73], 96, 131071⟩, ⟨0, [97927,63487,24571,8191,103,73], 82, 97927⟩]
    (all_cons_true s778 (all_cons_true s780 rfl)) (by decide +kernel)

theorem s784 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [97927,24571,8191,103,73,31], 71, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,24571,8191,103,73,31], 88, 131071⟩]
    (all_cons_true s783 rfl) (by decide +kernel)

theorem s791 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [253951,210943,131071,24571,9343,8191,6121], 115, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,253951,210943,131071,24571,9343,6121], 120, 262111⟩]
    (all_cons_true s790 rfl) (by decide +kernel)

theorem s806 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9343,6143,6121,103,31], 59, 9343⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9343,6143,103,31], 60, 12241⟩]
    (all_cons_true s805 rfl) (by decide +kernel)

theorem s810 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [33548287,4194271,524287,13183,12241,9343,31], 122, 33548287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,33548287,524287,13183,12241,9343,31], 125, 33554167⟩]
    (all_cons_true s809 rfl) (by decide +kernel)

theorem s819 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [391711,253951,16381,13183,9343], 88, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,391711,253951,16381,13183,9343], 107, 524287⟩]
    (all_cons_true s818 rfl) (by decide +kernel)

theorem s824 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [24481,13183,9343,8191,31], 70, 24481⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [63487,24481,13183,9343,8191], 81, 63487⟩]
    (all_cons_true s823 rfl) (by decide +kernel)

theorem s836 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [12535807,524287,210943,131071,126943,16381,73], 125, 12535807⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16248703,12535807,524287,210943,131071,16381,73], 132, 16248703⟩, ⟨1, [16777183,12535807,210943,131071,126943,16381,73], 130, 16777183⟩]
    (all_cons_true s833 (all_cons_true s835 rfl)) (by decide +kernel)

theorem s841 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [240607,131071,126943,16381,6121], 89, 240607⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,240607,131071,126943,16381,6121], 108, 524287⟩]
    (all_cons_true s840 rfl) (by decide +kernel)

theorem s844 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [149503,131071,126943,16381,6121,103], 95, 149503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [12535807,149503,131071,126943,16381,103], 106, 12535807⟩]
    (all_cons_true s843 rfl) (by decide +kernel)

theorem s849 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [12535807,524287,131071,79103,16381,3967,73], 117, 12535807⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16777183,12535807,131071,79103,16381,3967,73], 122, 16777183⟩]
    (all_cons_true s848 rfl) (by decide +kernel)

theorem s856 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [210943,149503,131071,16381,6121,3967], 101, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,210943,149503,131071,16381,6121,3967], 120, 524287⟩]
    (all_cons_true s855 rfl) (by decide +kernel)

theorem s864 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [13183,8191,6121,3967,73], 68, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,13183,6121,3967,73], 73, 262111⟩, ⟨1, [524287,13183,8191,6121,3967,73], 87, 524287⟩]
    (all_cons_true s862 (all_cons_true s863 rfl)) (by decide +kernel)

theorem s867 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [23801,8191,6121,103,73], 62, 23801⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [95203,8191,6121,103,73], 64, 95203⟩]
    (all_cons_true s866 rfl) (by decide +kernel)

theorem s872 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [210943,131071,12241,9343,3967], 84, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,210943,131071,12241,9343,3967], 103, 524287⟩]
    (all_cons_true s871 rfl) (by decide +kernel)

theorem s881 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [13183,12241,3967,73], 56, 13183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [28031,13183,12241,3967], 63, 28031⟩]
    (all_cons_true s880 rfl) (by decide +kernel)

theorem s887 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9887,6121,3967,73], 53, 9887⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [12241,9887,3967,73], 54, 12241⟩]
    (all_cons_true s886 rfl) (by decide +kernel)

theorem s891 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,1015423,786431,524287,131071,9343,3061,103], 136, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,1015423,786431,131071,9343,3061,103], 137, 1048573⟩]
    (all_cons_true s890 rfl) (by decide +kernel)

theorem s896 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1048447,1015423,524287,131071,9343,3061,103], 118, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,1015423,131071,9343,3061,103], 119, 1048573⟩]
    (all_cons_true s895 rfl) (by decide +kernel)

theorem s904 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [262111,131071,9343,7933,3061,103], 90, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,131071,9343,7933,3061,103], 109, 524287⟩]
    (all_cons_true s903 rfl) (by decide +kernel)

theorem s918 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [210943,131071,126943,16381,6143,3061,73], 105, 210943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,210943,131071,126943,16381,6143,3061,73], 124, 524287⟩]
    (all_cons_true s917 rfl) (by decide +kernel)

theorem s933 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,24481,8191,4943,73,31], 77, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,24481,8191,4943,73,31], 96, 524287⟩]
    (all_cons_true s932 rfl) (by decide +kernel)

theorem s937 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [79087,63487,12241,8191,73], 74, 79087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79087,63487,12241,8191,73], 91, 131071⟩]
    (all_cons_true s936 rfl) (by decide +kernel)

theorem s945 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [79087,9343,8191,6121,31], 69, 79087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,79087,9343,8191,6121,31], 86, 131071⟩]
    (all_cons_true s944 rfl) (by decide +kernel)

theorem s953 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [3967,1531,103,73], 46, 3967⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6143,3967,1531,103,73], 57, 6143⟩]
    (all_cons_true s952 rfl) (by decide +kernel)

theorem s960 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1048573,1048447,131071,3967,383,73], 115, 1685503⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [519962623,1685503,1048573,1048447,131071,383,73], 132, 519962623⟩, ⟨0, [402650111,1685503,1048573,1048447,3967,383,73], 125, 402650111⟩, ⟨0, [402603647,1685503,1048573,131071,3967,383,73], 122, 402603647⟩]
    (all_cons_true s957 (all_cons_true s958 (all_cons_true s959 rfl))) (by decide +kernel)

theorem s964 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [16248823,1048573,1048447,131071,823,383,73], 116, 16248823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [38273023,16248823,1048573,1048447,131071,823,383], 135, 38273023⟩, ⟨1, [25100287,16248823,1048573,1048447,131071,823,73], 132, 25100287⟩]
    (all_cons_true s962 (all_cons_true s963 rfl)) (by decide +kernel)

end SevenSegments
