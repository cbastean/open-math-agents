import HotMain0011
import HotMain0012
import HotMain0013
import HotMain0034
import HotMain0035
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1251 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [59747,37591,16381,1951], 65, 59747⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [75181,59747,16381,1951], 66, 75181⟩]
    (all_cons_true s1250 rfl) (by decide +kernel)

theorem s1255 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [23087,16381,1951,383,127], 64, 23087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [92347,16381,1951,383,127], 66, 92347⟩]
    (all_cons_true s1254 rfl) (by decide +kernel)

theorem s1261 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,75181,24571,1951,383,13], 80, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2405791,131071,24571,1951,383,13], 85, 2405791⟩]
    (all_cons_true s1260 rfl) (by decide +kernel)

theorem s1268 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [249727,131071,123127,6143,383,127], 89, 249727⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,249727,131071,123127,6143,383,127], 108, 524287⟩]
    (all_cons_true s1267 rfl) (by decide +kernel)

theorem s1275 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [98047,15607,6143,127,37,13], 68, 98047⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,98047,15607,6143,127,37,13], 85, 131071⟩]
    (all_cons_true s1274 rfl) (by decide +kernel)

theorem s1280 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [150343,131071,98047,15607,13], 79, 150343⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,150343,131071,98047,15607,13], 98, 524287⟩]
    (all_cons_true s1279 rfl) (by decide +kernel)

theorem s1289 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [28411,15607,383,127,13], 57, 28411⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,28411,15607,383,127,13], 74, 131071⟩]
    (all_cons_true s1288 rfl) (by decide +kernel)

theorem s1295 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨1, [67108351,54493183,50200573,7995391,1048573,262111,37591], 164, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [255852511,67108351,54493183,50200573,1048573,262111,37591], 169, 255852511⟩]
    (all_cons_true s1294 rfl) (by decide +kernel)

theorem s1312 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4811647,1048573,262111,131071,1663,383,61], 113, 4811647⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,4811647,1048573,262111,1663,383,61], 122, 67108351⟩, ⟨1, [54493183,4811647,1048573,262111,131071,383,61], 128, 54493183⟩]
    (all_cons_true s1308 (all_cons_true s1311 rfl)) (by decide +kernel)

theorem s1319 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [7995391,4194271,1568767,524287,262111,37591,1663], 139, 7995391⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [15990781,4194271,1568767,524287,262111,37591,1663], 140, 15990781⟩, ⟨0, [14434943,7995391,4194271,1568767,524287,262111,1663], 146, 14434943⟩]
    (all_cons_true s1317 (all_cons_true s1318 rfl)) (by decide +kernel)

theorem s1338 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1568767,524221,131071,37591,1663,61], 99, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1568767,524221,37591,1663,61], 104, 4194271⟩, ⟨1, [3405823,1568767,524221,131071,37591,61], 110, 3405823⟩]
    (all_cons_true s1336 (all_cons_true s1337 rfl)) (by decide +kernel)

theorem s1346 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [3405823,2096893,1048573,499711,131071,37591,383], 133, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,3405823,2096893,1048573,499711,37591,383], 138, 4194271⟩]
    (all_cons_true s1345 rfl) (by decide +kernel)

theorem s1353 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [1568767,1048573,1048447,499711,131071,37591,1663], 133, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1568767,1048573,1048447,499711,37591,1663], 138, 4194271⟩, ⟨1, [3405823,1568767,1048573,1048447,499711,131071,37591], 144, 3405823⟩]
    (all_cons_true s1351 (all_cons_true s1352 rfl)) (by decide +kernel)

theorem s1357 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [1568767,1048447,524287,499711,131071,37591,1663], 132, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [2096893,1568767,524287,499711,131071,37591,1663], 133, 2096893⟩]
    (all_cons_true s1356 rfl) (by decide +kernel)

theorem s1361 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,786431,524287,499711,131071,37591,1663,383], 138, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,786431,524287,499711,131071,37591,1663,383], 139, 2096893⟩]
    (all_cons_true s1360 rfl) (by decide +kernel)

theorem s1368 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,524287,374783,131071,37591,1663,383], 118, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1568767,1048447,524287,374783,131071,37591,1663], 130, 1568767⟩, ⟨0, [1048573,1048447,374783,131071,37591,1663,383], 119, 1048573⟩]
    (all_cons_true s1366 (all_cons_true s1367 rfl)) (by decide +kernel)

theorem s1373 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [1048447,786431,524287,131071,37591,1663,383,61], 125, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,1048447,786431,131071,37591,1663,383,61], 126, 1048573⟩]
    (all_cons_true s1372 rfl) (by decide +kernel)

theorem s1382 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,98047,37591,1663,61], 98, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,98047,37591,1663,61], 99, 1048573⟩]
    (all_cons_true s1381 rfl) (by decide +kernel)

theorem s1401 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [25100287,2096893,131071,31231,1663,127,37], 111, 25100287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [50200573,2096893,131071,31231,1663,127,37], 112, 50200573⟩, ⟨1, [54493183,25100287,2096893,131071,31231,127,37], 126, 54493183⟩, ⟨1, [67108351,25100287,2096893,31231,1663,127,37], 120, 67108351⟩]
    (all_cons_true s1396 (all_cons_true s1398 (all_cons_true s1400 rfl))) (by decide +kernel)

theorem s1415 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524221,31231,1663,383,127,37], 76, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,524221,31231,1663,383,127,37], 95, 524287⟩]
    (all_cons_true s1414 rfl) (by decide +kernel)

theorem s1425 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [262111,131071,36767,1663,127,61,37], 88, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,262111,131071,36767,1663,127,61,37], 107, 524287⟩]
    (all_cons_true s1424 rfl) (by decide +kernel)

theorem s1428 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,499711,131071,36767,1663,127,37], 123, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1048573,499711,131071,36767,1663,127,37], 124, 2096893⟩]
    (all_cons_true s1427 rfl) (by decide +kernel)

theorem s1436 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,131071,98047,48767,8191,1663,61,37], 112, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [3121087,524287,131071,98047,8191,1663,61,37], 118, 3121087⟩]
    (all_cons_true s1435 rfl) (by decide +kernel)

theorem s1444 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [131071,98047,72223,8191,1663,127], 91, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [262111,131071,98047,72223,1663,127], 96, 262111⟩]
    (all_cons_true s1443 rfl) (by decide +kernel)

theorem s1453 : ShapeChecker.valid (HotList128.window) (fun _ => true) 30 ⟨1, [9397,1663,383,61], 49, 9397⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [18793,1663,383,61], 50, 18793⟩]
    (all_cons_true s1452 rfl) (by decide +kernel)

theorem s1463 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [3135487,524287,246247,131071,127,61], 99, 3135487⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [67108351,3135487,524287,246247,127,61], 108, 67108351⟩, ⟨1, [33292033,3135487,524287,246247,61], 100, 33292033⟩, ⟨1, [63463423,3135487,524287,246247,131071], 112, 63463423⟩]
    (all_cons_true s1460 (all_cons_true s1461 (all_cons_true s1462 rfl))) (by decide +kernel)

theorem s1481 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [31231,14207,1531,127,13], 59, 31231⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,31231,14207,1531,127,13], 76, 131071⟩]
    (all_cons_true s1480 rfl) (by decide +kernel)

theorem s1495 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,131071,37591,16381,9187,61,13], 97, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,131071,37591,16381,9187,61,13], 98, 1048573⟩, ⟨0, [3821791,524287,131071,37591,16381,61], 102, 3821791⟩]
    (all_cons_true s1493 (all_cons_true s1494 rfl)) (by decide +kernel)

theorem s1503 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [18793,8191,2297,61,13], 57, 18793⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [31231,18793,8191,2297,13], 66, 31231⟩]
    (all_cons_true s1502 rfl) (by decide +kernel)

theorem s1510 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [26407,24571,16381,383,61,37], 72, 26407⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [52813,24571,16381,383,61,37], 73, 52813⟩]
    (all_cons_true s1509 rfl) (by decide +kernel)

theorem s1522 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,30781,1523,383,61], 66, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,131071,30781,1523,383,61], 85, 524287⟩]
    (all_cons_true s1521 rfl) (by decide +kernel)

theorem s1534 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [4194271,1048573,16381,887,487,127,13], 96, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [33554167,1048573,16381,887,487,127,13], 99, 33554167⟩, ⟨1, [33548287,4194271,1048573,887,487,127,13], 107, 33548287⟩, ⟨1, [66572383,4194271,1048573,887,487,13], 101, 66572383⟩, ⟨0, [49938431,4194271,1048573,16381,887,487,13], 113, 49938431⟩]
    (all_cons_true s1530 (all_cons_true s1531 (all_cons_true s1532 (all_cons_true s1533 rfl)))) (by decide +kernel)

theorem s1540 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [908287,524287,131071,16381,487,127,13], 100, 908287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,908287,131071,16381,487,127,13], 105, 16777183⟩]
    (all_cons_true s1539 rfl) (by decide +kernel)

theorem s1548 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨1, [524221,15583,887,127,13], 64, 524221⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524287,524221,15583,887,127,13], 83, 524287⟩]
    (all_cons_true s1547 rfl) (by decide +kernel)

theorem s1562 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [48767,8191,887,487,13], 60, 48767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [50647,48767,8191,887], 63, 50647⟩]
    (all_cons_true s1561 rfl) (by decide +kernel)

theorem s1565 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨1, [50647,8191,887,127], 56, 50647⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [56767,50647,8191,127], 62, 56767⟩]
    (all_cons_true s1564 rfl) (by decide +kernel)

theorem s1572 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [24571,15583,15391,8191,6091], 77, 24571⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [30781,24571,15583,8191,6091], 78, 30781⟩]
    (all_cons_true s1571 rfl) (by decide +kernel)

theorem s1584 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [6091,5843,37,13], 43, 6091⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [8191,6091,5843,37,13], 56, 8191⟩]
    (all_cons_true s1583 rfl) (by decide +kernel)

theorem s1590 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [37591,15583,8191,4603,13], 67, 37591⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [75181,15583,8191,4603,13], 68, 75181⟩]
    (all_cons_true s1589 rfl) (by decide +kernel)

theorem s1594 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [75181,16381,4603,487,13], 64, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,75181,16381,4603,487,13], 81, 131071⟩]
    (all_cons_true s1593 rfl) (by decide +kernel)

end SevenSegments
