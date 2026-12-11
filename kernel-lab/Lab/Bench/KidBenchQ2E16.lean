import Enumeration.Checker
open Enumeration
set_option maxRecDepth 100000

theorem kid0 : (child (natBase 2 12) 12 16 [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8] 16 1).isSome = true := by decide +kernel
theorem kid1 : (child (natBase 2 12) 12 16 [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8] 5 1).isSome = true := by decide +kernel
theorem kid2 : (child (natBase 2 12) 12 16 [426, 3504, 3432, 1568, 3956, 384, 2304, 3408, 3378, 176, 3904, 1968, 2228, 624, 2204, 552] 8 1).isSome = true := by decide +kernel
theorem kid3 : (child (natBase 2 12) 12 16 [2858, 3248, 1336, 3328, 564, 3232, 3680, 1152, 3474, 3200, 640, 1552, 1140, 1264, 4068, 552] 10 1).isSome = true := by decide +kernel
theorem kid4 : (child (natBase 2 12) 12 16 [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8] 3 1).isSome = true := by decide +kernel
theorem kid5 : (child (natBase 2 12) 12 16 [874, 2336, 248, 2224, 2036, 2592, 2256, 336, 3730, 3728, 1360, 192, 780, 1216, 1996, 1016] 7 1).isSome = true := by decide +kernel
