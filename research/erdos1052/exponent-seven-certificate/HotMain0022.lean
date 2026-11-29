import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2608 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [54493183,7995391,573763,262111,131071,19423,127], 133, 54493183⟩ = true := by decide +kernel

theorem s2609 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [64600897,7995391,573763,262111,131071,127], 119, 64600897⟩ = true := by decide +kernel

theorem s2614 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [7995391,1048447,776221,524287,155383,1663,751], 128, 7995391⟩ = true := by decide +kernel

theorem s2616 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [54493183,6152191,1048573,776221,155383,8191,61], 133, 54493183⟩ = true := by decide +kernel

theorem s2620 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [1048573,1048447,388111,155383,1663,751,61], 111, 1048573⟩ = true := by decide +kernel

theorem s2621 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [2096893,524287,388111,155383,1663,751,61], 111, 2096893⟩ = true := by decide +kernel

theorem s2625 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [1048573,262111,155383,1663,751,191,127,61], 105, 1048573⟩ = true := by decide +kernel

theorem s2627 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [388111,262111,155383,1663,751,61], 89, 388111⟩ = true := by decide +kernel

theorem s2629 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [573763,524287,499711,155383,8191,1663,127], 114, 573763⟩ = true := by decide +kernel

theorem s2633 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [63963007,6152191,1048573,524221,388111,19423,1663], 140, 63963007⟩ = true := by decide +kernel

theorem s2641 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [190753,19423,8191,1663,191,61], 78, 190753⟩ = true := by decide +kernel

theorem s2643 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [66572383,7995391,1270531,1048573,751,607], 117, 66572383⟩ = true := by decide +kernel

theorem s2644 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [157878271,7995391,1270531,1048573,16381,751], 123, 157878271⟩ = true := by decide +kernel

theorem s2647 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [7995391,6152191,1854991,1048573,16381,1663,127], 127, 7995391⟩ = true := by decide +kernel

theorem s2650 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1689607,1048573,16381,751,607,191,61], 96, 1689607⟩ = true := by decide +kernel

theorem s2652 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [7995391,573763,524287,16381,1663,607,127], 111, 7995391⟩ = true := by decide +kernel

theorem s2653 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [16777183,573763,16381,1663,607,127,61], 99, 16777183⟩ = true := by decide +kernel

theorem s2656 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [499711,16381,1663,751,607,191,127], 86, 499711⟩ = true := by decide +kernel

theorem s2660 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [636452863,33554167,16777183,1048447,499423,39727,751,127], 158, 636452863⟩ = true := by decide +kernel

theorem s2669 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [155383,131071,15607,8191,751,191,127,13], 98, 155383⟩ = true := by decide +kernel

theorem s2672 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [388111,131071,63127,16381,15607,751], 98, 388111⟩ = true := by decide +kernel

theorem s2677 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [5084671,1048447,19423,1951,751,127], 93, 5084671⟩ = true := by decide +kernel

theorem s2682 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [9931,6007,1951,607,127], 62, 9931⟩ = true := by decide +kernel

theorem s2685 : ShapeChecker.valid (HotList128.window) (fun _ => true) 29 ⟨0, [3301,751,607,191,61], 53, 3301⟩ = true := by decide +kernel

theorem s2688 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [776221,524287,131071,50647,16381,6007,19], 111, 776221⟩ = true := by decide +kernel

theorem s2694 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [131071,15583,8191,6007,191,127,19,13], 88, 131071⟩ = true := by decide +kernel

theorem s2695 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [39727,15583,8191,6007,127,19], 75, 39727⟩ = true := by decide +kernel

theorem s2699 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [15583,9931,8191,751,127,19], 70, 15583⟩ = true := by decide +kernel

theorem s2703 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [770047,524287,388111,131071,19423,487,13], 110, 770047⟩ = true := by decide +kernel

theorem s2706 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [155383,131071,487,191,127,47,13], 76, 155383⟩ = true := by decide +kernel

theorem s2708 : ShapeChecker.valid (HotList128.window) (fun _ => true) 28 ⟨0, [155383,487,191,127,47,13], 59, 155383⟩ = true := by decide +kernel

theorem s2710 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [770047,524287,15583,607,191,127,13], 89, 770047⟩ = true := by decide +kernel

theorem s2716 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [1048573,1048447,12241,751,607,487,127,13], 101, 1048573⟩ = true := by decide +kernel

theorem s2718 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [810367,524287,12241,8191,751,607,127], 100, 810367⟩ = true := by decide +kernel

theorem s2720 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [391711,8191,751,607,487,127,13], 79, 391711⟩ = true := by decide +kernel

theorem s2722 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,131071,50647,19423,6121,751,127], 103, 262111⟩ = true := by decide +kernel

theorem s2724 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [101293,19423,8191,6121,751,127], 82, 101293⟩ = true := by decide +kernel

theorem s2726 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [155383,131071,8191,6121,751,487,127,13], 98, 155383⟩ = true := by decide +kernel

theorem s2729 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,190753,131071,15583,6121,607,13], 101, 262111⟩ = true := by decide +kernel

theorem s2732 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [63127,15583,8191,6121,751,127], 81, 63127⟩ = true := by decide +kernel

end SevenSegments
