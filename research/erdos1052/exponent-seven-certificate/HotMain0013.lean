import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1491 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [33548287,1048573,131071,37591,9187,61,13], 109, 33548287⟩ = true := by decide +kernel

theorem s1492 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [67108351,1048573,37591,16381,9187,61,13], 107, 67108351⟩ = true := by decide +kernel

theorem s1494 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [3821791,524287,131071,37591,16381,61], 102, 3821791⟩ = true := by decide +kernel

theorem s1499 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15391,9187,8191,127,61], 62, 15391⟩ = true := by decide +kernel

theorem s1501 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,31231,18793,8191,2297,13], 83, 131071⟩ = true := by decide +kernel

theorem s1506 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [6343,2297,127,37], 45, 6343⟩ = true := by decide +kernel

theorem s1508 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [98047,52813,24571,16381,61,37], 81, 98047⟩ = true := by decide +kernel

theorem s1515 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [8191,4513,3301,383], 56, 8191⟩ = true := by decide +kernel

theorem s1517 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [7103,3301,383,61], 48, 7103⟩ = true := by decide +kernel

theorem s1519 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1568767,524287,131071,30781,1523,61], 97, 1568767⟩ = true := by decide +kernel

theorem s1520 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1048573,131071,30781,1523,383,61], 86, 1048573⟩ = true := by decide +kernel

theorem s1526 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [2927,383,127,37,13], 45, 2927⟩ = true := by decide +kernel

theorem s1527 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [6143,383,127,61,37,13], 52, 6143⟩ = true := by decide +kernel

theorem s1529 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [14881390591,33554167,1048573,16381,487,127,13], 123, 14881390591⟩ = true := by decide +kernel

theorem s1531 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [33548287,4194271,1048573,887,487,127,13], 107, 33548287⟩ = true := by decide +kernel

theorem s1532 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [66572383,4194271,1048573,887,487,13], 101, 66572383⟩ = true := by decide +kernel

theorem s1533 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [49938431,4194271,1048573,16381,887,487,13], 113, 49938431⟩ = true := by decide +kernel

theorem s1535 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [6291437,131071,16381,887,487,127,13], 92, 6291437⟩ = true := by decide +kernel

theorem s1537 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [33548287,16777183,908287,131071,487,127,13], 116, 33548287⟩ = true := by decide +kernel

theorem s1538 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [33292033,16777183,908287,16381,487,13], 106, 33292033⟩ = true := by decide +kernel

theorem s1542 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [810367,131071,16381,887,127], 78, 810367⟩ = true := by decide +kernel

theorem s1545 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [414881791,524287,524221,887,127], 94, 414881791⟩ = true := by decide +kernel

theorem s1546 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [805304831,524221,15583,887,127,13], 92, 805304831⟩ = true := by decide +kernel

theorem s1549 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,262111,15583,887,127,13], 82, 524287⟩ = true := by decide +kernel

theorem s1551 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [414881791,131071,8191,887,127], 86, 414881791⟩ = true := by decide +kernel

theorem s1552 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [382967807,131071,8191,887,127,13], 88, 382967807⟩ = true := by decide +kernel

theorem s1553 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [402650111,15583,8191,887,127,13], 85, 402650111⟩ = true := by decide +kernel

theorem s1555 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [786431,524287,15583,8191,887,127,13], 95, 786431⟩ = true := by decide +kernel

theorem s1557 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [195071,15583,8191,887,13], 67, 195071⟩ = true := by decide +kernel

theorem s1558 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [405157,8191,887,127], 59, 405157⟩ = true := by decide +kernel

theorem s1560 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [56767,50647,48767,8191], 69, 56767⟩ = true := by decide +kernel

theorem s1563 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [101293,56767,8191,127], 63, 101293⟩ = true := by decide +kernel

theorem s1567 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [56767,6143,487,127,13], 57, 56767⟩ = true := by decide +kernel

theorem s1570 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,30781,24571,15583,8191,6091], 95, 131071⟩ = true := by decide +kernel

theorem s1573 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [30781,15583,8191,6143,6091], 76, 30781⟩ = true := by decide +kernel

theorem s1575 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,15391,6143,6091,487], 71, 16381⟩ = true := by decide +kernel

theorem s1580 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [6091,3847,487], 44, 6091⟩ = true := by decide +kernel

theorem s1582 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15391,8191,6091,5843], 61, 15391⟩ = true := by decide +kernel

theorem s1587 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [262111,75181,15583,4603,13], 73, 262111⟩ = true := by decide +kernel

theorem s1588 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,75181,15583,8191,4603,13], 85, 131071⟩ = true := by decide +kernel

end SevenSegments
