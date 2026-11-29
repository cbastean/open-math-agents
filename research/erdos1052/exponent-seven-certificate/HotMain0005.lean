import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s609 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [524221,131071,97927,24571,9343,7927,1663,127], 120, 524221⟩ = true := by decide +kernel

theorem s614 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [783421,524287,16381,9343,7927,6143,1663,127], 118, 783421⟩ = true := by decide +kernel

theorem s620 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [97927,24571,18541,16381,7927,1663], 92, 97927⟩ = true := by decide +kernel

theorem s631 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [3301,3061,991,73], 50, 3301⟩ = true := by decide +kernel

theorem s635 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [5062171,4194271,524287,126943,97927,73], 112, 5062171⟩ = true := by decide +kernel

theorem s641 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6267367,524287,149503,131071,126943,1663,761], 122, 6267367⟩ = true := by decide +kernel

theorem s649 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,9343,6121,3967,1663,761], 86, 524287⟩ = true := by decide +kernel

theorem s652 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [63463,8191,3061,1663,761,73], 76, 63463⟩ = true := by decide +kernel

theorem s656 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [253951,24481,9343,8191,1663,761], 88, 253951⟩ = true := by decide +kernel

theorem s665 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [7927,1531,761,73,13], 52, 7927⟩ = true := by decide +kernel

theorem s669 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [1663,1531,1523,73,31], 52, 1663⟩ = true := by decide +kernel

theorem s673 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16777183,4194271,63487,16381,383,311,127,73], 115, 16777183⟩ = true := by decide +kernel

theorem s678 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,74167,16381,383,311,31], 78, 131071⟩ = true := by decide +kernel

theorem s680 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,16381,311,127,73,31], 66, 98047⟩ = true := by decide +kernel

theorem s682 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,47491,18541,8191,311], 77, 131071⟩ = true := by decide +kernel

theorem s684 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [63487,18541,8191,383,311], 69, 63487⟩ = true := by decide +kernel

theorem s690 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [61590973,16777183,8126431,2096893,131071,12241,6143], 146, 61590973⟩ = true := by decide +kernel

theorem s693 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [16252861,2096893,524287,131071,13183,12241,6143,73], 136, 16252861⟩ = true := by decide +kernel

theorem s696 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1572607,1048447,524287,253951,131071,13183,12241,73], 137, 1572607⟩ = true := by decide +kernel

theorem s697 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [4194271,1048447,524287,253951,13183,12241,6143,73], 134, 4194271⟩ = true := by decide +kernel

theorem s699 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1566847,1048573,253951,131071,13183,8191,6143,73], 130, 1566847⟩ = true := by decide +kernel

theorem s702 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1572607,391711,253951,131071,13183,8191,73], 116, 1572607⟩ = true := by decide +kernel

theorem s704 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,507901,131071,13183,12241,6143,73], 111, 1048447⟩ = true := by decide +kernel

theorem s707 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6267367,2096893,524287,131071,13183,6143,73,31], 126, 6267367⟩ = true := by decide +kernel

theorem s708 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [4194271,2096893,783421,524287,13183,6143,73,31], 128, 4194271⟩ = true := by decide +kernel

theorem s710 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [65003713,6267367,1572607,524287,131071,13183,73], 134, 65003713⟩ = true := by decide +kernel

theorem s714 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [6267367,1572607,1048573,131071,13183,8191,73,31], 127, 6267367⟩ = true := by decide +kernel

theorem s718 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,524287,391711,131071,13183,6143,73,31], 121, 1048447⟩ = true := by decide +kernel

theorem s721 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,262111,131071,13183,12241,6143,73,31], 115, 1048573⟩ = true := by decide +kernel

theorem s724 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,131071,13183,12241,8191,6143,73,31], 109, 524287⟩ = true := by decide +kernel

theorem s726 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [524287,253951,149503,13183,12241,8191,6143], 116, 524287⟩ = true := by decide +kernel

theorem s728 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [262111,149503,13183,12241,6143,31], 89, 262111⟩ = true := by decide +kernel

theorem s730 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [391711,262111,253951,13183,6143,73], 96, 391711⟩ = true := by decide +kernel

theorem s733 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [97927,13183,8191,6143,73,31], 76, 97927⟩ = true := by decide +kernel

theorem s735 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [16252861,4194271,1048573,210943,97927,16381,6143,73], 142, 16252861⟩ = true := by decide +kernel

theorem s742 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,253951,240607,131071,97927,16381,6143], 124, 524287⟩ = true := by decide +kernel

theorem s747 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [33548287,6267367,1572607,524287,131071,63487,103,73], 142, 33548287⟩ = true := by decide +kernel

theorem s753 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [240607,131071,63487,16381,12241,6143], 100, 240607⟩ = true := by decide +kernel

theorem s756 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [1572607,783421,524287,253951,210943,149503,131071,16381], 152, 1572607⟩ = true := by decide +kernel

theorem s765 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [962431,524287,253951,24571,24481,8191], 108, 962431⟩ = true := by decide +kernel

end SevenSegments
