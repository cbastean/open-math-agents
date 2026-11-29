import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1307 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [401554051,67108351,4811647,1048573,1663,61], 124, 401554051⟩ = true := by decide +kernel

theorem s1309 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [200800771,54493183,4811647,1048573,262111,61], 130, 200800771⟩ = true := by decide +kernel

theorem s1310 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [255850591,54493183,4811647,1048573,262111,383], 133, 255850591⟩ = true := by decide +kernel

theorem s1313 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [25100287,6291437,262111,131071,37591,1663,61], 123, 25100287⟩ = true := by decide +kernel

theorem s1316 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [16777183,15990781,4194271,1568767,262111,37591,1663], 145, 16777183⟩ = true := by decide +kernel

theorem s1318 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [14434943,7995391,4194271,1568767,524287,262111,1663], 146, 14434943⟩ = true := by decide +kernel

theorem s1320 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [16777183,4811647,4194271,1568767,262111,1663,61], 134, 16777183⟩ = true := by decide +kernel

theorem s1323 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [7995391,3405823,1568767,524287,262111,131071,37591], 145, 7995391⟩ = true := by decide +kernel

theorem s1324 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4811647,3405823,1568767,524287,262111,131071,61], 135, 4811647⟩ = true := by decide +kernel

theorem s1326 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4811647,1568767,524287,262111,131071,1663,61], 124, 4811647⟩ = true := by decide +kernel

theorem s1327 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [3145721,1568767,262111,131071,37591,1663,61], 118, 3145721⟩ = true := by decide +kernel

theorem s1329 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,1495231,524287,262111,37591,1663], 116, 4194271⟩ = true := by decide +kernel

theorem s1330 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,1495231,524287,262111,131071,37591], 122, 3405823⟩ = true := by decide +kernel

theorem s1332 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [3405823,524287,262111,131071,37591,383,61], 116, 3405823⟩ = true := by decide +kernel

theorem s1333 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [3145721,262111,131071,37591,1663,383,61], 106, 3145721⟩ = true := by decide +kernel

theorem s1335 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4811647,4194271,1568767,524221,1663,61], 111, 4811647⟩ = true := by decide +kernel

theorem s1337 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,1568767,524221,131071,37591,61], 110, 3405823⟩ = true := by decide +kernel

theorem s1339 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1495231,524221,131071,37591,1663], 93, 1495231⟩ = true := by decide +kernel

theorem s1341 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [499711,262111,131071,37591,1663,383], 99, 499711⟩ = true := by decide +kernel

theorem s1342 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [374783,262111,131071,37591,1663,383], 97, 374783⟩ = true := by decide +kernel

theorem s1344 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [25100287,4194271,3405823,2096893,1048573,499711,37591], 154, 25100287⟩ = true := by decide +kernel

theorem s1347 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4811647,4194271,2096893,1048573,499711,1663,383], 134, 4811647⟩ = true := by decide +kernel

theorem s1350 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [6291437,4194271,1568767,1048447,499711,37591,1663], 139, 6291437⟩ = true := by decide +kernel

theorem s1352 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [3405823,1568767,1048573,1048447,499711,131071,37591], 144, 3405823⟩ = true := by decide +kernel

theorem s1355 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [3405823,2096893,1568767,524287,499711,131071,37591], 144, 3405823⟩ = true := by decide +kernel

theorem s1359 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [4194271,2096893,786431,524287,499711,37591,1663,383], 144, 4194271⟩ = true := by decide +kernel

theorem s1365 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [2096893,1568767,524287,374783,131071,37591,1663], 131, 2096893⟩ = true := by decide +kernel

theorem s1367 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,374783,131071,37591,1663,383], 119, 1048573⟩ = true := by decide +kernel

theorem s1371 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1568767,1048573,1048447,786431,131071,37591,1663,61], 138, 1568767⟩ = true := by decide +kernel

theorem s1375 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,1048447,131071,37591,1663,383,61], 108, 1048573⟩ = true := by decide +kernel

theorem s1378 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [196583,131071,37591,1663,383,61], 84, 196583⟩ = true := by decide +kernel

theorem s1380 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,1048573,1048447,98047,37591,61], 110, 3405823⟩ = true := by decide +kernel

theorem s1384 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499711,98047,37591,8191,1663], 85, 499711⟩ = true := by decide +kernel

theorem s1386 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [1048447,75181,1663,383,61], 72, 1048447⟩ = true := by decide +kernel

theorem s1387 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [2405791,8191,1663,383,61], 70, 2405791⟩ = true := by decide +kernel

theorem s1389 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [79823,37591,8191,383,61], 68, 79823⟩ = true := by decide +kernel

theorem s1391 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [532610821,50200573,131071,31231,1663,37], 113, 532610821⟩ = true := by decide +kernel

theorem s1392 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [653918207,50200573,2096893,131071,31231,127,37], 129, 653918207⟩ = true := by decide +kernel

theorem s1393 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1743768583,50200573,2096893,31231,127,37], 115, 1743768583⟩ = true := by decide +kernel

theorem s1394 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2147483647,50200573,2096893,131071,31231,1663,127,37], 143, 2147483647⟩ = true := by decide +kernel

end SevenSegments
