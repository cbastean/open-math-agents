import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s767 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [507901,24571,24481,8191,103,73], 83, 507901⟩ = true := by decide +kernel

theorem s769 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048447,131071,24571,24481,103,73,31], 93, 1048447⟩ = true := by decide +kernel

theorem s770 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786271,131071,24481,8191,103,73,31], 91, 786271⟩ = true := by decide +kernel

theorem s772 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [210943,24571,24481,8191,73,31], 80, 210943⟩ = true := by decide +kernel

theorem s773 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,24571,24481,103,73,31], 74, 262111⟩ = true := by decide +kernel

theorem s774 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [240607,24571,24481,8191,31], 74, 240607⟩ = true := by decide +kernel

theorem s777 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [149503,131071,63487,24571,12241,8191,103], 107, 149503⟩ = true := by decide +kernel

theorem s779 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [131071,97927,63487,24571,8191,103,73], 99, 131071⟩ = true := by decide +kernel

theorem s782 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [149503,131071,97927,24571,8191,103,31], 99, 149503⟩ = true := by decide +kernel

theorem s785 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [149503,131071,24571,12241,8191,103,31], 96, 149503⟩ = true := by decide +kernel

theorem s789 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [507901,262111,210943,131071,24571,9343,6121], 121, 507901⟩ = true := by decide +kernel

theorem s792 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,210943,131071,24571,9343,6121,31], 107, 262111⟩ = true := by decide +kernel

theorem s794 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [253951,131071,24571,9343,8191,6121,103], 104, 253951⟩ = true := by decide +kernel

theorem s796 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,63487,24571,9343,8191,6121,103], 102, 131071⟩ = true := by decide +kernel

theorem s798 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [210943,24571,9343,8191,6121,31], 85, 210943⟩ = true := by decide +kernel

theorem s800 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [379501,16381,9343,6143,103], 74, 379501⟩ = true := by decide +kernel

theorem s804 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [13183,12241,9343,6143,31], 67, 13183⟩ = true := by decide +kernel

theorem s808 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨1, [100278271,33554167,33548287,524287,13183,9343,31], 138, 100278271⟩ = true := by decide +kernel

theorem s811 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [16777183,4194271,16381,13183,12241,9343,31], 116, 16777183⟩ = true := by decide +kernel

theorem s812 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [32505793,4194271,16381,13183,12241,9343], 112, 32505793⟩ = true := by decide +kernel

theorem s814 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3145721,131071,16381,13183,12241,9343,31], 107, 3145721⟩ = true := by decide +kernel

theorem s817 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [783421,524287,253951,16381,13183,9343], 108, 783421⟩ = true := by decide +kernel

theorem s822 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [131071,63487,24481,13183,9343,8191], 98, 131071⟩ = true := by decide +kernel

theorem s827 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [9887,9343,8191,6121,31], 66, 9887⟩ = true := by decide +kernel

theorem s829 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [12241,8191,103,73,31], 55, 12241⟩ = true := by decide +kernel

theorem s832 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [16777183,16248703,12535807,210943,131071,16381,73], 137, 16777183⟩ = true := by decide +kernel

theorem s834 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [30797677,16777183,12535807,131071,126943,16381], 131, 30797677⟩ = true := by decide +kernel

theorem s839 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [3145721,240607,131071,126943,16381,6121], 109, 3145721⟩ = true := by decide +kernel

theorem s842 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [16248703,12535807,149503,131071,16381,103], 113, 16248703⟩ = true := by decide +kernel

theorem s847 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [33548287,16777183,12535807,131071,79103,3967,73], 133, 33548287⟩ = true := by decide +kernel

theorem s853 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [1048573,210943,149503,131071,16381,6121,3967], 121, 1048573⟩ = true := by decide +kernel

theorem s854 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [2031103,524287,210943,149503,131071,16381,6121], 129, 2031103⟩ = true := by decide +kernel

theorem s859 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [90227,16381,6121,3967], 64, 90227⟩ = true := by decide +kernel

theorem s861 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,262111,13183,6121,3967,73], 92, 524287⟩ = true := by decide +kernel

theorem s863 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524287,13183,8191,6121,3967,73], 87, 524287⟩ = true := by decide +kernel

theorem s865 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,95203,8191,6121,103,73], 81, 131071⟩ = true := by decide +kernel

theorem s868 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [12241,8191,3967,103,73], 62, 12241⟩ = true := by decide +kernel

theorem s870 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [786431,524287,210943,131071,12241,9343,3967], 121, 786431⟩ = true := by decide +kernel

theorem s873 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [391711,131071,9343,3967,103], 78, 391711⟩ = true := by decide +kernel

theorem s875 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [131071,126943,12241,9343,103], 78, 131071⟩ = true := by decide +kernel

end SevenSegments
