import ShapeChecker
import HotList128

namespace SevenSegments
open FrontierChecker

set_option maxRecDepth 10000
set_option maxHeartbeats 100000000

theorem s2911 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [1237441,1048447,524287,155383,131071,12241,61], 122, 1237441⟩ = true := by decide +kernel

theorem s2915 : ShapeChecker.valid (HotList128.window) (fun _ => true) 14 ⟨0, [191154967,33554167,1048573,524221,19423,6007,103], 134, 191154967⟩ = true := by decide +kernel

theorem s2921 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,391711,262111,131071,19423,6007,103,61], 121, 524287⟩ = true := by decide +kernel

theorem s2923 : ShapeChecker.valid (HotList128.window) (fun _ => true) 17 ⟨0, [1048573,524221,499711,131071,19423,12241,6007,103], 131, 1048573⟩ = true := by decide +kernel

theorem s2928 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524287,391711,210943,131071,19423,8191,6007,61], 127, 524287⟩ = true := by decide +kernel

theorem s2930 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [262111,210943,131071,19423,12241,6007,61], 108, 262111⟩ = true := by decide +kernel

theorem s2932 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [499711,391711,131071,19423,8191,6007,103], 110, 499711⟩ = true := by decide +kernel

theorem s2935 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [7995391,1048447,131071,97927,19423,6007,103], 119, 7995391⟩ = true := by decide +kernel

theorem s2938 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [262111,97927,19423,6007,103,61], 83, 262111⟩ = true := by decide +kernel

theorem s2939 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [155383,97927,8191,6007,103,61], 81, 155383⟩ = true := by decide +kernel

theorem s2941 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [524221,391711,155383,6007,103,61], 89, 524221⟩ = true := by decide +kernel

theorem s2944 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [262111,210943,155383,12241,6007,61], 94, 262111⟩ = true := by decide +kernel

theorem s2948 : ShapeChecker.valid (HotList128.window) (fun _ => true) 20 ⟨0, [1566847,1237441,131071,16381,607,61], 96, 1566847⟩ = true := by decide +kernel

theorem s2951 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [499711,391711,16381,6007,607,103], 89, 499711⟩ = true := by decide +kernel

theorem s2953 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [210943,16381,12241,6007,607,61], 82, 210943⟩ = true := by decide +kernel

theorem s2955 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [24481,8191,6007,607,103,61], 71, 24481⟩ = true := by decide +kernel

theorem s2957 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [19423,13183,8191,6121,6007,61], 81, 19423⟩ = true := by decide +kernel

theorem s2962 : ShapeChecker.valid (HotList128.window) (fun _ => true) 19 ⟨0, [7995391,131071,24481,19423,16381,13183,751], 115, 7995391⟩ = true := by decide +kernel

theorem s2972 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [33554167,2096893,1048573,499423,19423,6007,1531,103], 138, 33554167⟩ = true := by decide +kernel

theorem s2979 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,131071,19423,15607,6007,1531,103], 102, 262111⟩ = true := by decide +kernel

theorem s2980 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [195967,131071,19423,15607,8191,6007,103], 104, 195967⟩ = true := by decide +kernel

theorem s2982 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [262111,155383,15607,6007,1531,103], 88, 262111⟩ = true := by decide +kernel

theorem s2986 : ShapeChecker.valid (HotList128.window) (fun _ => true) 16 ⟨0, [2147483647,2147477503,100335583,155383,131071,16381,6007,1951,103], 176, 2147483647⟩ = true := by decide +kernel

theorem s2990 : ShapeChecker.valid (HotList128.window) (fun _ => true) 18 ⟨0, [33548287,4194271,1048573,155383,6007,1951,1531,103], 134, 33548287⟩ = true := by decide +kernel

theorem s3002 : ShapeChecker.valid (HotList128.window) (fun _ => true) 21 ⟨0, [49209343,33548287,524287,131071,98047,823,607,61], 137, 49209343⟩ = true := by decide +kernel

theorem s3004 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [31981567,524287,131071,98047,16381,6007,823,607], 132, 31981567⟩ = true := by decide +kernel

theorem s3005 : ShapeChecker.valid (HotList128.window) (fun _ => true) 22 ⟨0, [31975711,524287,131071,98047,6007,823,607], 118, 31975711⟩ = true := by decide +kernel

theorem s3010 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [155383,131071,98047,8191,6007,823,61], 101, 155383⟩ = true := by decide +kernel

theorem s3017 : ShapeChecker.valid (HotList128.window) (fun _ => true) 27 ⟨0, [6007,1951,1213,383,103], 58, 6007⟩ = true := by decide +kernel

theorem s3019 : ShapeChecker.valid (HotList128.window) (fun _ => true) 26 ⟨0, [48991,13183,1213,751,61], 64, 48991⟩ = true := by decide +kernel

theorem s3024 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [154723,131071,15607,8191,3061,607], 91, 154723⟩ = true := by decide +kernel

theorem s3027 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [131071,19423,8191,3061,1951,823,47], 91, 131071⟩ = true := by decide +kernel

theorem s3033 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [48991,16381,1213,823,61,47], 70, 48991⟩ = true := by decide +kernel

theorem s3035 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [131071,11467,8191,1531,1213,823], 83, 131071⟩ = true := by decide +kernel

theorem s3042 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [500167,262111,195967,131071,15583,47], 100, 500167⟩ = true := by decide +kernel

theorem s3044 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [210943,195967,131071,15583,8191,607,47], 103, 210943⟩ = true := by decide +kernel

theorem s3046 : ShapeChecker.valid (HotList128.window) (fun _ => true) 25 ⟨0, [210943,131071,15583,8191,1531,607,47], 96, 210943⟩ = true := by decide +kernel

theorem s3048 : ShapeChecker.valid (HotList128.window) (fun _ => true) 24 ⟨0, [1048447,524287,48991,15583,607,103,47], 99, 1048447⟩ = true := by decide +kernel

theorem s3052 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524287,155383,131071,48991,8191,487,103,47], 112, 524287⟩ = true := by decide +kernel

theorem s3054 : ShapeChecker.valid (HotList128.window) (fun _ => true) 23 ⟨0, [524221,131071,48991,19423,487,103,47], 96, 524221⟩ = true := by decide +kernel

end SevenSegments
