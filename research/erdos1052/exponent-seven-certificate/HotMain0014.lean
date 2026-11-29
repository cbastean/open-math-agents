import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1592 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [524287,131071,75181,16381,4603,487,13], 100, 524287⟩ = true := by decide +kernel

theorem s1597 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [9397,8191,4603,487,13], 60, 9397⟩ = true := by decide +kernel

theorem s1600 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨0, [3847,1151,487,127], 47, 3847⟩ = true := by decide +kernel

theorem s1602 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [747871,524287,150343,131071,24571,8191,1663], 120, 747871⟩ = true := by decide +kernel

theorem s1609 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [16381,9397,6143,5843,1663], 72, 16381⟩ = true := by decide +kernel

theorem s1614 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [6143,1663,487,127,37], 55, 6143⟩ = true := by decide +kernel

theorem s1616 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨1, [761,487,37,13], 38, 761⟩ = true := by decide +kernel

theorem s1618 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [499423,56701,52813,8191], 74, 499423⟩ = true := by decide +kernel

theorem s1623 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [131071,26407,16381,15607,443], 79, 131071⟩ = true := by decide +kernel

theorem s1627 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [16381,3301,1951,443], 56, 16381⟩ = true := by decide +kernel

theorem s1629 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,6143,3301,1951,443], 88, 262111⟩ = true := by decide +kernel

theorem s1634 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,131071,10627,1951,127,13], 101, 1048573⟩ = true := by decide +kernel

theorem s1642 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,170047,131071,1663,127,61], 107, 1048573⟩ = true := by decide +kernel

theorem s1649 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [262111,131071,28351,2927,1663,127], 88, 262111⟩ = true := by decide +kernel

theorem s1654 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [15493,8191,6143,1663,443], 68, 15493⟩ = true := by decide +kernel

theorem s1657 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [1951,1663,443,127], 48, 1951⟩ = true := by decide +kernel

theorem s1659 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [1523,443,61,13], 38, 1523⟩ = true := by decide +kernel

theorem s1661 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [2147483647,2096893,524287,499711,131071,37591,311], 141, 2147483647⟩ = true := by decide +kernel

theorem s1663 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4811647,4194271,1048447,524287,499711,311], 121, 4811647⟩ = true := by decide +kernel

theorem s1666 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048573,499711,131071,37591,8191,311], 103, 1048573⟩ = true := by decide +kernel

theorem s1669 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048573,1048447,955391,131071,37591,61], 107, 1048573⟩ = true := by decide +kernel

theorem s1672 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [786431,524287,131071,37591,8191,311,61], 107, 786431⟩ = true := by decide +kernel

theorem s1676 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [262111,131071,48767,311,61,37], 79, 262111⟩ = true := by decide +kernel

theorem s1679 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,131071,46027,127,61], 74, 262111⟩ = true := by decide +kernel

theorem s1682 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [524287,31231,8191,311,127,37], 78, 524287⟩ = true := by decide +kernel

theorem s1683 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [262111,31231,311,127,37], 64, 262111⟩ = true := by decide +kernel

theorem s1685 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [131071,8191,311,127,61,37], 67, 131071⟩ = true := by decide +kernel

theorem s1686 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [75883,8191,127,37], 52, 75883⟩ = true := by decide +kernel

theorem s1689 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524221,131071,3547,1951,761,13], 81, 524221⟩ = true := by decide +kernel

theorem s1691 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,249727,131071,8191,3547,761,13], 101, 524287⟩ = true := by decide +kernel

theorem s1699 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1816063,524287,131071,16381,1951,1663,1523], 112, 1816063⟩ = true := by decide +kernel

theorem s1709 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [75181,59743,8191,1951], 65, 75181⟩ = true := by decide +kernel

theorem s1717 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [402650111,1685503,1048573,1048447,786271,61,37], 129, 402650111⟩ = true := by decide +kernel

theorem s1718 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [1610283007,1685503,1048573,1048447,131071,61,37], 130, 1610283007⟩ = true := by decide +kernel

theorem s1719 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [402603647,1685503,1048573,786271,131071,61,37], 126, 402603647⟩ = true := by decide +kernel

theorem s1720 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [591654493,1685503,1048573,1048447,786271], 120, 591654493⟩ = true := by decide +kernel

theorem s1721 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [465567743,1685503,1048573,1048447,786271,131071,61], 141, 465567743⟩ = true := by decide +kernel

theorem s1722 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [465564191,1685503,1048573,1048447,786271,61], 124, 465564191⟩ = true := by decide +kernel

theorem s1723 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [511703623,1685503,1048447,786271,131071,37], 122, 511703623⟩ = true := by decide +kernel

theorem s1724 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [310377607,1685503,1048447,786271,131071,61], 122, 310377607⟩ = true := by decide +kernel

end SevenSegments
