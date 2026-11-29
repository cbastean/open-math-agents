import HotMain0010
import HotMain0011
import HotMain0012
import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s1250 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [75181,59747,16381,1951], 66, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,75181,59747,16381,1951], 83, 131071⟩]
    (all_cons_true s1249 rfl) (by decide +kernel)

theorem s1254 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [92347,16381,1951,383,127], 66, 92347⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [131071,92347,16381,1951,383,127], 83, 131071⟩]
    (all_cons_true s1253 rfl) (by decide +kernel)

theorem s1260 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [2405791,131071,24571,1951,383,13], 85, 2405791⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2405791,24571,1951,383,13], 90, 4194271⟩]
    (all_cons_true s1259 rfl) (by decide +kernel)

theorem s1267 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [524287,249727,131071,123127,6143,383,127], 108, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1048573,249727,131071,123127,6143,383,127], 109, 1048573⟩]
    (all_cons_true s1266 rfl) (by decide +kernel)

theorem s1274 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,98047,15607,6143,127,37,13], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [246271,131071,98047,15607,6143,127], 94, 246271⟩]
    (all_cons_true s1273 rfl) (by decide +kernel)

theorem s1279 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [524287,150343,131071,98047,15607,13], 98, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1202743,524287,131071,98047,15607,13], 101, 1202743⟩]
    (all_cons_true s1278 rfl) (by decide +kernel)

theorem s1288 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [131071,28411,15607,383,127,13], 74, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [499423,131071,28411,383,127,13], 79, 499423⟩]
    (all_cons_true s1287 rfl) (by decide +kernel)

theorem s1294 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨1, [255852511,67108351,54493183,50200573,1048573,262111,37591], 169, 255852511⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [307945471,255852511,67108351,54493183,50200573,1048573,262111], 182, 307945471⟩]
    (all_cons_true s1293 rfl) (by decide +kernel)

theorem s1301 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [15990781,1048573,262111,131071,37591,1663,383], 124, 15990781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [54493183,15990781,1048573,262111,131071,37591,383], 139, 54493183⟩, ⟨1, [25100287,15990781,1048573,262111,131071,37591,1663], 140, 25100287⟩]
    (all_cons_true s1299 (all_cons_true s1300 rfl)) (by decide +kernel)

theorem s1303 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [14434943,7995391,1048573,262111,131071,1663,383], 130, 14434943⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [67108351,14434943,7995391,1048573,262111,1663,383], 139, 67108351⟩]
    (all_cons_true s1302 rfl) (by decide +kernel)

theorem s1308 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [67108351,4811647,1048573,262111,1663,383,61], 122, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [163053823,67108351,4811647,1048573,262111,61], 130, 163053823⟩, ⟨0, [100650623,67108351,4811647,1048573,1663,383,61], 129, 100650623⟩, ⟨1, [401554051,67108351,4811647,1048573,1663,61], 124, 401554051⟩]
    (all_cons_true s1305 (all_cons_true s1306 (all_cons_true s1307 rfl))) (by decide +kernel)

theorem s1311 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [54493183,4811647,1048573,262111,131071,383,61], 128, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [200800771,54493183,4811647,1048573,262111,61], 130, 200800771⟩, ⟨1, [255850591,54493183,4811647,1048573,262111,383], 133, 255850591⟩]
    (all_cons_true s1309 (all_cons_true s1310 rfl)) (by decide +kernel)

theorem s1314 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [6291437,262111,131071,37591,1663,383,61], 107, 6291437⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [25100287,6291437,262111,131071,37591,1663,61], 123, 25100287⟩]
    (all_cons_true s1313 rfl) (by decide +kernel)

theorem s1317 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [15990781,4194271,1568767,524287,262111,37591,1663], 140, 15990781⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,15990781,4194271,1568767,262111,37591,1663], 145, 16777183⟩]
    (all_cons_true s1316 rfl) (by decide +kernel)

theorem s1321 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [4811647,4194271,1568767,524287,262111,1663,61], 129, 4811647⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [16777183,4811647,4194271,1568767,262111,1663,61], 134, 16777183⟩]
    (all_cons_true s1320 rfl) (by decide +kernel)

theorem s1325 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [3405823,1568767,524287,262111,131071,37591,61], 128, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [7995391,3405823,1568767,524287,262111,131071,37591], 145, 7995391⟩, ⟨1, [4811647,3405823,1568767,524287,262111,131071,61], 135, 4811647⟩]
    (all_cons_true s1323 (all_cons_true s1324 rfl)) (by decide +kernel)

theorem s1331 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1495231,524287,262111,131071,37591,1663], 111, 1495231⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,1495231,524287,262111,37591,1663], 116, 4194271⟩, ⟨1, [3405823,1495231,524287,262111,131071,37591], 122, 3405823⟩]
    (all_cons_true s1329 (all_cons_true s1330 rfl)) (by decide +kernel)

theorem s1336 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [4194271,1568767,524221,37591,1663,61], 104, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4811647,4194271,1568767,524221,1663,61], 111, 4811647⟩]
    (all_cons_true s1335 rfl) (by decide +kernel)

theorem s1345 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨1, [4194271,3405823,2096893,1048573,499711,37591,383], 138, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [25100287,4194271,3405823,2096893,1048573,499711,37591], 154, 25100287⟩]
    (all_cons_true s1344 rfl) (by decide +kernel)

theorem s1348 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,2096893,1048573,499711,37591,1663,383], 127, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4811647,4194271,2096893,1048573,499711,1663,383], 134, 4811647⟩]
    (all_cons_true s1347 rfl) (by decide +kernel)

theorem s1351 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨1, [4194271,1568767,1048573,1048447,499711,37591,1663], 138, 4194271⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [6291437,4194271,1568767,1048447,499711,37591,1663], 139, 6291437⟩]
    (all_cons_true s1350 rfl) (by decide +kernel)

theorem s1356 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨1, [2096893,1568767,524287,499711,131071,37591,1663], 133, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3405823,2096893,1568767,524287,499711,131071,37591], 144, 3405823⟩]
    (all_cons_true s1355 rfl) (by decide +kernel)

theorem s1360 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [2096893,786431,524287,499711,131071,37591,1663,383], 139, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,2096893,786431,524287,499711,37591,1663,383], 144, 4194271⟩]
    (all_cons_true s1359 rfl) (by decide +kernel)

theorem s1366 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1568767,1048447,524287,374783,131071,37591,1663], 130, 1568767⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [2096893,1568767,524287,374783,131071,37591,1663], 131, 2096893⟩]
    (all_cons_true s1365 rfl) (by decide +kernel)

theorem s1372 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048573,1048447,786431,131071,37591,1663,383,61], 126, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [1568767,1048573,1048447,786431,131071,37591,1663,61], 138, 1568767⟩]
    (all_cons_true s1371 rfl) (by decide +kernel)

theorem s1376 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [1048447,524287,131071,37591,1663,383,61], 107, 1048447⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,1048447,131071,37591,1663,383,61], 108, 1048573⟩]
    (all_cons_true s1375 rfl) (by decide +kernel)

theorem s1381 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨1, [1048573,1048447,98047,37591,1663,61], 99, 1048573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [3405823,1048573,1048447,98047,37591,61], 110, 3405823⟩]
    (all_cons_true s1380 rfl) (by decide +kernel)

theorem s1388 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨1, [75181,8191,1663,383,61], 65, 75181⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048447,75181,1663,383,61], 72, 1048447⟩, ⟨1, [2405791,8191,1663,383,61], 70, 2405791⟩]
    (all_cons_true s1386 (all_cons_true s1387 rfl)) (by decide +kernel)

theorem s1396 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [50200573,2096893,131071,31231,1663,127,37], 112, 50200573⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [532610821,50200573,131071,31231,1663,37], 113, 532610821⟩, ⟨0, [653918207,50200573,2096893,131071,31231,127,37], 129, 653918207⟩, ⟨1, [1743768583,50200573,2096893,31231,127,37], 115, 1743768583⟩, ⟨1, [2147483647,50200573,2096893,131071,31231,1663,127,37], 143, 2147483647⟩, ⟨0, [1204813751,2096893,131071,31231,1663,127,37], 115, 1204813751⟩]
    (all_cons_true s1391 (all_cons_true s1392 (all_cons_true s1393 (all_cons_true s1394 (all_cons_true s1395 rfl))))) (by decide +kernel)

theorem s1398 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [54493183,25100287,2096893,131071,31231,127,37], 126, 54493183⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [326959097,25100287,2096893,131071,31231,127,37], 127, 326959097⟩]
    (all_cons_true s1397 rfl) (by decide +kernel)

theorem s1400 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨1, [67108351,25100287,2096893,31231,1663,127,37], 120, 67108351⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [536866807,25100287,2096893,31231,1663,127,37], 123, 536866807⟩]
    (all_cons_true s1399 rfl) (by decide +kernel)

theorem s1405 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [3405823,1048447,131071,31231,383,127,37], 105, 3405823⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [4194271,3405823,1048447,31231,383,127,37], 110, 4194271⟩]
    (all_cons_true s1404 rfl) (by decide +kernel)

theorem s1414 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [524287,524221,31231,1663,383,127,37], 95, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [1048573,524221,31231,1663,383,127,37], 96, 1048573⟩, ⟨0, [749543,524287,524221,1663,383,127,37], 98, 749543⟩]
    (all_cons_true s1412 (all_cons_true s1413 rfl)) (by decide +kernel)

theorem s1419 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [195071,31231,8191,1663,383,37], 79, 195071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [524287,195071,31231,8191,1663,383,37], 98, 524287⟩]
    (all_cons_true s1418 rfl) (by decide +kernel)

theorem s1424 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [524287,262111,131071,36767,1663,127,61,37], 107, 524287⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,524287,262111,36767,1663,127,61,37], 112, 4194271⟩]
    (all_cons_true s1423 rfl) (by decide +kernel)

theorem s1427 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [2096893,1048573,499711,131071,36767,1663,127,37], 124, 2096893⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [63963007,2096893,1048573,131071,36767,1663,127,37], 131, 63963007⟩]
    (all_cons_true s1426 rfl) (by decide +kernel)

theorem s1435 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [3121087,524287,131071,98047,8191,1663,61,37], 118, 3121087⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [4194271,3121087,524287,98047,8191,1663,61,37], 123, 4194271⟩]
    (all_cons_true s1434 rfl) (by decide +kernel)

theorem s1440 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [131071,48767,8191,1663,383,61,37], 85, 131071⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [262111,131071,48767,1663,383,61,37], 90, 262111⟩]
    (all_cons_true s1439 rfl) (by decide +kernel)

theorem s1443 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨1, [262111,131071,98047,72223,1663,127], 96, 262111⟩ = true := by
  exact ShapeChecker.join_segment [⟨1, [524221,131071,98047,72223,1663,127], 97, 524221⟩]
    (all_cons_true s1442 rfl) (by decide +kernel)

theorem s1448 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [79823,8191,383,127,61,37], 65, 79823⟩ = true := by
  exact ShapeChecker.join_segment [⟨0, [98047,79823,8191,127,61,37], 73, 98047⟩]
    (all_cons_true s1447 rfl) (by decide +kernel)

end SevenSegments
