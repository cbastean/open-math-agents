import HotMain0005
import HotMain0006
import HotMain0007
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s691 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [30795487,16777183,8126431,2096893,131071,12241,6143], 145, 30795487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [61590973,16777183,8126431,2096893,131071,12241,6143], 146, 61590973⟩]
    (all_cons_true s690 rfl) (by decide +kernel)

theorem s700 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,253951,131071,13183,12241,8191,6143,73], 123, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1566847,1048573,253951,131071,13183,8191,6143,73], 130, 1566847⟩]
    (all_cons_true s699 rfl) (by decide +kernel)

theorem s703 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [391711,253951,131071,13183,8191,6143,73], 108, 391711⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1572607,391711,253951,131071,13183,8191,73], 116, 1572607⟩]
    (all_cons_true s702 rfl) (by decide +kernel)

theorem s705 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [507901,131071,13183,12241,8191,6143,73], 104, 507901⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,507901,131071,13183,12241,6143,73], 111, 1048447⟩]
    (all_cons_true s704 rfl) (by decide +kernel)

theorem s709 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [2096893,783421,524287,131071,13183,6143,73,31], 123, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,2096893,524287,131071,13183,6143,73,31], 126, 6267367⟩, ⟨0, [4194271,2096893,783421,524287,13183,6143,73,31], 128, 4194271⟩]
    (all_cons_true s707 (all_cons_true s708 rfl)) (by decide +kernel)

theorem s711 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6267367,1572607,1048447,524287,131071,13183,73,31], 133, 6267367⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [65003713,6267367,1572607,524287,131071,13183,73], 134, 65003713⟩]
    (all_cons_true s710 rfl) (by decide +kernel)

theorem s715 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1572607,1048573,783421,131071,13183,8191,73,31], 124, 1572607⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6267367,1572607,1048573,131071,13183,8191,73,31], 127, 6267367⟩]
    (all_cons_true s714 rfl) (by decide +kernel)

theorem s722 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,262111,131071,13183,12241,6143,73,31], 114, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,262111,131071,13183,12241,6143,73,31], 115, 1048573⟩]
    (all_cons_true s721 rfl) (by decide +kernel)

theorem s727 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [253951,149503,13183,12241,8191,6143], 97, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,149503,13183,12241,8191,6143], 116, 524287⟩]
    (all_cons_true s726 rfl) (by decide +kernel)

theorem s731 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,253951,13183,12241,6143,73], 91, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [391711,262111,253951,13183,6143,73], 96, 391711⟩]
    (all_cons_true s730 rfl) (by decide +kernel)

theorem s736 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [8126431,4194271,1048573,210943,97927,16381,6143,73], 141, 8126431⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [16252861,4194271,1048573,210943,97927,16381,6143,73], 142, 16252861⟩]
    (all_cons_true s735 rfl) (by decide +kernel)

theorem s743 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [253951,240607,131071,97927,16381,6143], 105, 253951⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,253951,240607,131071,97927,16381,6143], 124, 524287⟩]
    (all_cons_true s742 rfl) (by decide +kernel)

theorem s748 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6267367,1572607,524287,131071,63487,16381,103,73], 131, 6267367⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,6267367,1572607,524287,131071,63487,103,73], 142, 33548287⟩]
    (all_cons_true s747 rfl) (by decide +kernel)

theorem s757 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [783421,524287,253951,210943,149503,131071,16381,6143], 144, 783421⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1572607,783421,524287,253951,210943,149503,131071,16381], 152, 1572607⟩]
    (all_cons_true s756 rfl) (by decide +kernel)

theorem s766 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,253951,24571,24481,8191,103,73], 101, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [962431,524287,253951,24571,24481,8191], 108, 962431⟩]
    (all_cons_true s765 rfl) (by decide +kernel)

theorem s771 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,24571,24481,8191,103,73,31], 86, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048447,131071,24571,24481,103,73,31], 93, 1048447⟩, ⟨0, [786271,131071,24481,8191,103,73,31], 91, 786271⟩]
    (all_cons_true s769 (all_cons_true s770 rfl)) (by decide +kernel)

theorem s778 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,63487,24571,12241,8191,103,73], 96, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,63487,24571,12241,8191,103], 107, 149503⟩]
    (all_cons_true s777 rfl) (by decide +kernel)

theorem s780 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [97927,63487,24571,8191,103,73], 82, 97927⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,97927,63487,24571,8191,103,73], 99, 131071⟩]
    (all_cons_true s779 rfl) (by decide +kernel)

theorem s783 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,97927,24571,8191,103,73,31], 88, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,97927,24571,8191,103,31], 99, 149503⟩]
    (all_cons_true s782 rfl) (by decide +kernel)

theorem s786 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,24571,12241,8191,103,73,31], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [149503,131071,24571,12241,8191,103,31], 96, 149503⟩]
    (all_cons_true s785 rfl) (by decide +kernel)

theorem s790 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,253951,210943,131071,24571,9343,6121], 120, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [507901,262111,210943,131071,24571,9343,6121], 121, 507901⟩]
    (all_cons_true s789 rfl) (by decide +kernel)

theorem s797 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [63487,24571,9343,8191,6121,103], 85, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,63487,24571,9343,8191,6121,103], 102, 131071⟩]
    (all_cons_true s796 rfl) (by decide +kernel)

theorem s801 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [16381,9343,6143,6121,103,31], 73, 16381⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [379501,16381,9343,6143,103], 74, 379501⟩]
    (all_cons_true s800 rfl) (by decide +kernel)

theorem s805 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,9343,6143,103,31], 60, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [13183,12241,9343,6143,31], 67, 13183⟩]
    (all_cons_true s804 rfl) (by decide +kernel)

theorem s809 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [33554167,33548287,524287,13183,12241,9343,31], 125, 33554167⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [100278271,33554167,33548287,524287,13183,9343,31], 138, 100278271⟩]
    (all_cons_true s808 rfl) (by decide +kernel)

theorem s818 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [524287,391711,253951,16381,13183,9343], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [783421,524287,253951,16381,13183,9343], 108, 783421⟩]
    (all_cons_true s817 rfl) (by decide +kernel)

theorem s823 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [63487,24481,13183,9343,8191], 81, 63487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,63487,24481,13183,9343,8191], 98, 131071⟩]
    (all_cons_true s822 rfl) (by decide +kernel)

theorem s833 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [16248703,12535807,524287,210943,131071,16381,73], 132, 16248703⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,16248703,12535807,210943,131071,16381,73], 137, 16777183⟩]
    (all_cons_true s832 rfl) (by decide +kernel)

theorem s835 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [16777183,12535807,210943,131071,126943,16381,73], 130, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [30797677,16777183,12535807,131071,126943,16381], 131, 30797677⟩]
    (all_cons_true s834 rfl) (by decide +kernel)

theorem s840 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,240607,131071,126943,16381,6121], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3145721,240607,131071,126943,16381,6121], 109, 3145721⟩]
    (all_cons_true s839 rfl) (by decide +kernel)

theorem s843 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [12535807,149503,131071,126943,16381,103], 106, 12535807⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16248703,12535807,149503,131071,16381,103], 113, 16248703⟩]
    (all_cons_true s842 rfl) (by decide +kernel)

theorem s848 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [16777183,12535807,131071,79103,16381,3967,73], 122, 16777183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [33548287,16777183,12535807,131071,79103,3967,73], 133, 33548287⟩]
    (all_cons_true s847 rfl) (by decide +kernel)

theorem s855 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [524287,210943,149503,131071,16381,6121,3967], 120, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,210943,149503,131071,16381,6121,3967], 121, 1048573⟩, ⟨1, [2031103,524287,210943,149503,131071,16381,6121], 129, 2031103⟩]
    (all_cons_true s853 (all_cons_true s854 rfl)) (by decide +kernel)

theorem s862 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [262111,13183,6121,3967,73], 73, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,262111,13183,6121,3967,73], 92, 524287⟩]
    (all_cons_true s861 rfl) (by decide +kernel)

theorem s866 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [95203,8191,6121,103,73], 64, 95203⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,95203,8191,6121,103,73], 81, 131071⟩]
    (all_cons_true s865 rfl) (by decide +kernel)

theorem s871 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [524287,210943,131071,12241,9343,3967], 103, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [786431,524287,210943,131071,12241,9343,3967], 121, 786431⟩]
    (all_cons_true s870 rfl) (by decide +kernel)

theorem s876 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [126943,12241,9343,103], 61, 126943⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [131071,126943,12241,9343,103], 78, 131071⟩]
    (all_cons_true s875 rfl) (by decide +kernel)

theorem s880 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [28031,13183,12241,3967], 63, 28031⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28031,13183,12241,3967], 80, 131071⟩]
    (all_cons_true s879 rfl) (by decide +kernel)

theorem s884 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [7933,6121,103,73], 49, 7933⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [13183,7933,6121,73], 56, 13183⟩]
    (all_cons_true s883 rfl) (by decide +kernel)

theorem s886 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [12241,9887,3967,73], 54, 12241⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [126943,12241,9887,73], 59, 126943⟩]
    (all_cons_true s885 rfl) (by decide +kernel)

end SevenSegments
