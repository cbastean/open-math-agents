import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1395 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1204813751,2096893,131071,31231,1663,127,37], 115, 1204813751⟩ = true := by decide +kernel

theorem s1397 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [326959097,25100287,2096893,131071,31231,127,37], 127, 326959097⟩ = true := by decide +kernel

theorem s1399 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [536866807,25100287,2096893,31231,1663,127,37], 123, 536866807⟩ = true := by decide +kernel

theorem s1402 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [36977503,2096893,131071,1663,383,127], 100, 36977503⟩ = true := by decide +kernel

theorem s1404 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,3405823,1048447,31231,383,127,37], 110, 4194271⟩ = true := by decide +kernel

theorem s1406 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [4194271,1048447,31231,1663,383,127,37], 99, 4194271⟩ = true := by decide +kernel

theorem s1408 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [1568767,131071,31231,8191,1663,127,37], 99, 1568767⟩ = true := by decide +kernel

theorem s1409 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [749543,131071,8191,1663,383,127,37], 90, 749543⟩ = true := by decide +kernel

theorem s1410 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [786431,131071,31231,8191,1663,383,127,37], 105, 786431⟩ = true := by decide +kernel

theorem s1412 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,524221,31231,1663,383,127,37], 96, 1048573⟩ = true := by decide +kernel

theorem s1413 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [749543,524287,524221,1663,383,127,37], 98, 749543⟩ = true := by decide +kernel

theorem s1416 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524287,262111,31231,1663,383,127,37], 94, 524287⟩ = true := by decide +kernel

theorem s1418 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [524287,195071,31231,8191,1663,383,37], 98, 524287⟩ = true := by decide +kernel

theorem s1420 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [524287,31231,8191,1663,383,127,37], 89, 524287⟩ = true := by decide +kernel

theorem s1421 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [196583,31231,1663,383,127,37], 73, 196583⟩ = true := by decide +kernel

theorem s1423 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [4194271,524287,262111,36767,1663,127,61,37], 112, 4194271⟩ = true := by decide +kernel

theorem s1426 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [63963007,2096893,1048573,131071,36767,1663,127,37], 131, 63963007⟩ = true := by decide +kernel

theorem s1434 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [4194271,3121087,524287,98047,8191,1663,61,37], 123, 4194271⟩ = true := by decide +kernel

theorem s1439 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [262111,131071,48767,1663,383,61,37], 90, 262111⟩ = true := by decide +kernel

theorem s1442 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [524221,131071,98047,72223,1663,127], 97, 524221⟩ = true := by decide +kernel

theorem s1447 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,79823,8191,127,61,37], 73, 98047⟩ = true := by decide +kernel

theorem s1449 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [98047,8191,1663,127,61,37], 69, 98047⟩ = true := by decide +kernel

theorem s1451 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [524287,18793,1663,383,61], 69, 524287⟩ = true := by decide +kernel

theorem s1454 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [98047,7103,1663,127,61], 62, 98047⟩ = true := by decide +kernel

theorem s1456 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3405823,6143,383,127,61,37], 70, 3405823⟩ = true := by decide +kernel

theorem s1459 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [100335583,67108351,524287,246247,127,61], 113, 100335583⟩ = true := by decide +kernel

theorem s1461 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [33292033,3135487,524287,246247,61], 100, 33292033⟩ = true := by decide +kernel

theorem s1462 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [63463423,3135487,524287,246247,131071], 112, 63463423⟩ = true := by decide +kernel

theorem s1464 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [16777183,4194271,246247,1531,127,61], 98, 16777183⟩ = true := by decide +kernel

theorem s1466 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [3145721,246247,131071,1531,127,61], 89, 3145721⟩ = true := by decide +kernel

theorem s1468 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,499711,246247,1531,127], 87, 4194271⟩ = true := by decide +kernel

theorem s1471 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [499711,131071,30781,1531,127], 79, 499711⟩ = true := by decide +kernel

theorem s1474 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [131071,31231,15391,1531,127], 74, 131071⟩ = true := by decide +kernel

theorem s1476 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [123127,48991,127,61], 56, 123127⟩ = true := by decide +kernel

theorem s1479 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [909247,131071,31231,1531,127,13], 82, 909247⟩ = true := by decide +kernel

theorem s1482 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [48991,14207,127,61,13], 55, 48991⟩ = true := by decide +kernel

theorem s1484 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [31231,18371,127,37,13], 54, 31231⟩ = true := by decide +kernel

theorem s1486 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [499711,9397,1531,13], 57, 499711⟩ = true := by decide +kernel

theorem s1488 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [15493,1531,37,13], 44, 15493⟩ = true := by decide +kernel

theorem s1489 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [31231,1531,127,37,13], 52, 31231⟩ = true := by decide +kernel

end SevenSegments
