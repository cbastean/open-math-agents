import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1822 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,1048447,524287,315967,61,37], 101, 4194271⟩ = true := by decide +kernel

theorem s1826 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [786431,524287,499711,131071,8191,4937,37], 114, 786431⟩ = true := by decide +kernel

theorem s1829 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,262111,131071,4937,61,37], 88, 524287⟩ = true := by decide +kernel

theorem s1831 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [374783,131071,8191,4937,37], 75, 374783⟩ = true := by decide +kernel

theorem s1833 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [262111,4937,61,37], 52, 262111⟩ = true := by decide +kernel

theorem s1836 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [262111,31231,28411,823], 68, 262111⟩ = true := by decide +kernel

theorem s1837 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,31231,28411,8191,823], 82, 524287⟩ = true := by decide +kernel

theorem s1839 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [56821,8191,823,61], 55, 56821⟩ = true := by decide +kernel

theorem s1841 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,16381,7103,823,61], 70, 131071⟩ = true := by decide +kernel

theorem s1843 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [19751,8191,7103,61], 55, 19751⟩ = true := by decide +kernel

theorem s1847 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524221,210943,131071,3547,61], 82, 524221⟩ = true := by decide +kernel

theorem s1850 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [262111,131071,3547,103,61], 70, 262111⟩ = true := by decide +kernel

theorem s1852 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,79103,8191,3547,61], 73, 131071⟩ = true := by decide +kernel

theorem s1856 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [56767,24571,13183,8191,61], 72, 56767⟩ = true := by decide +kernel

theorem s1861 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,131071,79087,56767,16381,61], 98, 1048573⟩ = true := by decide +kernel

theorem s1870 : ShapeChecker.valid (HotList128.window) (fun _ => true) 32 ⟨2, [1951,103,37], 35, 1951⟩ = true := by decide +kernel

theorem s1872 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,15583,8191,6121,191,37,13], 84, 524287⟩ = true := by decide +kernel

theorem s1874 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,16381,6121,487,191,37,13], 78, 131071⟩ = true := by decide +kernel

theorem s1876 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [36037,8191,6121,191,13], 61, 36037⟩ = true := by decide +kernel

theorem s1878 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [15391,12241,487,191], 53, 15391⟩ = true := by decide +kernel

theorem s1881 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [8191,3061,487,191,37,13], 59, 8191⟩ = true := by decide +kernel

theorem s1888 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1048447,783421,524287,131071,61561,991,751], 120, 1048447⟩ = true := by decide +kernel

theorem s1890 : ShapeChecker.valid (HotList128.window) (fun _ => true) 15 ⟨0, [64946143,2096893,1048573,391711,131071,61561,751], 137, 64946143⟩ = true := by decide +kernel

theorem s1897 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [67108351,6152191,2029567,1048573,262111,61561,12241], 146, 67108351⟩ = true := by decide +kernel

theorem s1903 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [492487,131071,12241,8191,991,751], 91, 492487⟩ = true := by decide +kernel

theorem s1905 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,391711,123121,8191,991,751], 96, 524287⟩ = true := by decide +kernel

theorem s1907 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,123121,12241,991,751], 77, 262111⟩ = true := by decide +kernel

theorem s1909 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,61561,12241,991,751], 76, 262111⟩ = true := by decide +kernel

theorem s1911 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [97927,30781,8191,991,751], 73, 97927⟩ = true := by decide +kernel

theorem s1913 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1048573,262111,131071,123127,24481,991,751], 115, 1048573⟩ = true := by decide +kernel

theorem s1922 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048447,524287,131071,123127,7927,6121,751], 117, 1048447⟩ = true := by decide +kernel

theorem s1923 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [783487,524287,131071,123127,8191,7927,751], 117, 783487⟩ = true := by decide +kernel

theorem s1929 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [30781,12241,7927,751], 60, 30781⟩ = true := by decide +kernel

theorem s1934 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [15391,12241,6007,991], 59, 15391⟩ = true := by decide +kernel

theorem s1941 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1778071,1048573,1015423,131071,16381,6121,1663], 124, 1778071⟩ = true := by decide +kernel

theorem s1944 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1015423,783487,524287,131071,16381,6007,1663,37], 127, 1015423⟩ = true := by decide +kernel

theorem s1951 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [16381,12241,6007,3967,1663,37], 77, 16381⟩ = true := by decide +kernel

theorem s1962 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [2029567,131071,16381,191,47,37,13], 83, 2029567⟩ = true := by decide +kernel

theorem s1969 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [16777183,3135487,776221,131071,126943,823,37], 123, 16777183⟩ = true := by decide +kernel

theorem s1972 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1948861,524287,388111,131071,126943,1531], 112, 1948861⟩ = true := by decide +kernel

end SevenSegments
