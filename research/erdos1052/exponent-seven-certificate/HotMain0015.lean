import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1726 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1048573,786271,131071,823,61,37], 109, 2096893⟩ = true := by decide +kernel

theorem s1728 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [100663097,33554167,7995391,2096893,1685503,786271,37], 150, 100663097⟩ = true := by decide +kernel

theorem s1733 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [3145721,2096893,1685503,786271,131071,61,37], 120, 3145721⟩ = true := by decide +kernel

theorem s1737 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4194271,1048447,974431,786271,524287,61], 117, 4194271⟩ = true := by decide +kernel

theorem s1739 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,3897721,786271,524287,8191,61], 112, 4194271⟩ = true := by decide +kernel

theorem s1742 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1048573,974431,786271,131071,8191,61], 106, 1048573⟩ = true := by decide +kernel

theorem s1744 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,786431,786271,131071,8191,823,61,37], 119, 1048573⟩ = true := by decide +kernel

theorem s1745 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,786431,786271,524287,131071,823,61,37], 125, 1048447⟩ = true := by decide +kernel

theorem s1748 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [7995391,7795441,4194271,2096893,524287,24571], 133, 7995391⟩ = true := by decide +kernel

theorem s1753 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [3897721,1048447,524287,131071,24571,61], 109, 3897721⟩ = true := by decide +kernel

theorem s1755 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,1948861,1048573,1048447,24571,61], 114, 4194271⟩ = true := by decide +kernel

theorem s1756 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [6291437,1948861,1048447,131071,24571,61], 110, 6291437⟩ = true := by decide +kernel

theorem s1761 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,786431,131071,24571,823,61,37], 121, 1048573⟩ = true := by decide +kernel

theorem s1763 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [974431,786431,524287,131071,24571,8191,61], 118, 974431⟩ = true := by decide +kernel

theorem s1765 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1685503,1048573,1048447,131071,24571,61,37], 114, 1685503⟩ = true := by decide +kernel

theorem s1768 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [730823,524287,131071,24571,8191,61], 98, 730823⟩ = true := by decide +kernel

theorem s1770 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4194271,2096893,499711,24571,823,37], 126, 16777183⟩ = true := by decide +kernel

theorem s1773 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [10113017,1048447,524287,499711,131071,24571,37], 127, 10113017⟩ = true := by decide +kernel

theorem s1776 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [786271,524287,499711,131071,8191,823,37], 113, 786271⟩ = true := by decide +kernel

theorem s1777 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,499711,131071,24571,8191,823,37], 109, 1048573⟩ = true := by decide +kernel

theorem s1779 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048447,786271,499711,131071,823,37], 101, 1048447⟩ = true := by decide +kernel

theorem s1781 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [974431,499711,131071,24571,8191], 94, 974431⟩ = true := by decide +kernel

theorem s1783 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1685503,786271,262111,131071,61,37], 97, 1685503⟩ = true := by decide +kernel

theorem s1785 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,1948861,262111,24571,61], 92, 4194271⟩ = true := by decide +kernel

theorem s1789 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786271,374783,131071,8191,823,37], 92, 786271⟩ = true := by decide +kernel

theorem s1790 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,374783,131071,24571,8191,823,37], 106, 524287⟩ = true := by decide +kernel

theorem s1792 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,786271,131071,8191,823,61,37], 99, 786431⟩ = true := by decide +kernel

theorem s1794 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [196583,131071,24571,823,61,37], 79, 196583⟩ = true := by decide +kernel

theorem s1795 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [365411,131071,24571,8191,61], 78, 365411⟩ = true := by decide +kernel

theorem s1797 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524221,499711,24571,823,37], 78, 524221⟩ = true := by decide +kernel

theorem s1799 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524221,24571,823,61,37], 65, 524221⟩ = true := by decide +kernel

theorem s1800 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [374783,262111,24571,823,37], 75, 374783⟩ = true := by decide +kernel

theorem s1802 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [499711,24571,8191,823,37], 72, 499711⟩ = true := by decide +kernel

theorem s1803 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [196583,24571,823,61,37], 62, 196583⟩ = true := by decide +kernel

theorem s1805 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524221,131071,31231,6143,823,37], 89, 524221⟩ = true := by decide +kernel

theorem s1808 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [60901,31231,8191,6143], 67, 60901⟩ = true := by decide +kernel

theorem s1810 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,60901,36857,8191,61], 76, 131071⟩ = true := by decide +kernel

theorem s1812 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [72223,36857,8191,823], 63, 72223⟩ = true := by decide +kernel

theorem s1814 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [524287,19751,8191,6143,61,37], 79, 524287⟩ = true := by decide +kernel

theorem s1818 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [536866807,10110943,2096893,524287,61,37], 114, 536866807⟩ = true := by decide +kernel

end SevenSegments
