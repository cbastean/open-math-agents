import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s444 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [2147483647,97452031,1048447,524287,131071,191,127,73,13], 147, 2147483647⟩ = true := by decide +kernel

theorem s445 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [872413567,97452031,1048447,131071,191,127,73], 123, 872413567⟩ = true := by decide +kernel

theorem s447 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [99356671,1048447,524287,131071,1487,73,13], 112, 99356671⟩ = true := by decide +kernel

theorem s450 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [4194271,388111,8191,1487,73,13], 83, 4194271⟩ = true := by decide +kernel

theorem s453 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [149503,8191,1487,191,127,13], 68, 149503⟩ = true := by decide +kernel

theorem s456 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [4194271,524287,524221,253951,149503,1523,191,13], 126, 4194271⟩ = true := by decide +kernel

theorem s462 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [223087,131071,8191,1523,31,13], 76, 223087⟩ = true := by decide +kernel

theorem s464 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [1048447,524287,131071,63487,1523,191,73,13], 109, 1048447⟩ = true := by decide +kernel

theorem s468 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [149503,8191,1523,191,31,13], 66, 149503⟩ = true := by decide +kernel

theorem s471 : ShapeChecker.valid (HotList128.window) (fun _ => true) 31 ⟨0, [6143,191,127,73,31,13], 51, 6143⟩ = true := by decide +kernel

theorem s473 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [3405823,783421,524287,190207,131071,9343,8191,127], 137, 3405823⟩ = true := by decide +kernel

theorem s477 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,262111,190207,131071,12241,9343,1663,127], 125, 524287⟩ = true := by decide +kernel

theorem s480 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,524221,391711,131071,9343,1663,743,127], 123, 524287⟩ = true := by decide +kernel

theorem s485 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [97927,9343,8191,1663,743,127], 79, 97927⟩ = true := by decide +kernel

theorem s487 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1554733,524287,380383,262111,131071,9343,1663], 126, 1554733⟩ = true := by decide +kernel

theorem s491 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [524287,380383,131071,9343,8191,6121,1663,127], 120, 524287⟩ = true := by decide +kernel

theorem s496 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [97927,74167,11887,8191,1663], 79, 97927⟩ = true := by decide +kernel

theorem s498 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [97927,11887,8191,1663,127,73], 76, 97927⟩ = true := by decide +kernel

theorem s500 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [18541,16381,11887,6121,1663], 74, 18541⟩ = true := by decide +kernel

theorem s503 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [1566847,1048573,131071,18541,16381,1663,743], 115, 1566847⟩ = true := by decide +kernel

theorem s507 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [391711,190207,18541,16381,1663], 84, 391711⟩ = true := by decide +kernel

theorem s513 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [23773,12241,9343,1663,127], 68, 23773⟩ = true := by decide +kernel

theorem s519 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,149503,131071,95071,3061,1663,127], 107, 262111⟩ = true := by decide +kernel

theorem s523 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [760567,524287,131071,74167,8191,3061,1663], 116, 760567⟩ = true := by decide +kernel

theorem s532 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [391711,149503,131071,95071,52813,8191], 107, 391711⟩ = true := by decide +kernel

theorem s534 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [391711,262111,131071,95071,52813,73], 101, 391711⟩ = true := by decide +kernel

theorem s537 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [1048573,131071,97927,95071,52813,8191,73], 114, 1048573⟩ = true := by decide +kernel

theorem s542 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,52813,12241,8191,2971,73], 86, 131071⟩ = true := by decide +kernel

theorem s545 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [149503,131071,95071,16381,12241,3301], 99, 149503⟩ = true := by decide +kernel

theorem s549 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [131071,47533,12241,8191,3301,73], 86, 131071⟩ = true := by decide +kernel

theorem s552 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [24481,8191,3301,2971,73], 66, 24481⟩ = true := by decide +kernel

theorem s554 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,131071,95071,26407,9343,8191,6121], 115, 524287⟩ = true := by decide +kernel

theorem s559 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [16777183,4194271,52813,23767,16381,6121,73], 118, 16777183⟩ = true := by decide +kernel

theorem s572 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [3301,3061,743,73], 48, 3301⟩ = true := by decide +kernel

theorem s576 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [524287,131071,12241,9343,8191,7927,6091,13], 114, 524287⟩ = true := by decide +kernel

theorem s578 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [97927,9343,8191,7927,6091,13], 81, 97927⟩ = true := by decide +kernel

theorem s581 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [194911,131071,24481,16381,7927,73,13], 95, 194911⟩ = true := by decide +kernel

theorem s588 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [60727,16381,12241,6091,991], 75, 60727⟩ = true := by decide +kernel

theorem s596 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [2029567,524287,131071,6121,1663,1523,73], 106, 2029567⟩ = true := by decide +kernel

theorem s601 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [131071,16381,7927,6091,1663,1531,73], 93, 131071⟩ = true := by decide +kernel

end SevenSegments
