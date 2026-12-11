import Enumeration.RuleC
open Enumeration
set_option maxRecDepth 100000

theorem t0 : (levelBound2 (natBase 2 12) 12 16 16 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t1 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t2 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [426, 3504, 3432, 1568, 3956, 384, 2304, 3408, 3378, 176, 3904, 1968, 2228, 624, 2204, 552]).1 > 0 := by decide +kernel
theorem t3 : (levelBound2 (natBase 2 12) 12 16 10 (pascalRows 16 [1]) [2858, 3248, 1336, 3328, 564, 3232, 3680, 1152, 3474, 3200, 640, 1552, 1140, 1264, 4068, 552]).1 > 0 := by decide +kernel
theorem t4 : (levelBound2 (natBase 2 12) 12 16 3 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t5 : (levelBound2 (natBase 2 12) 12 16 7 (pascalRows 16 [1]) [874, 2336, 248, 2224, 2036, 2592, 2256, 336, 3730, 3728, 1360, 192, 780, 1216, 1996, 1016]).1 > 0 := by decide +kernel
theorem t6 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [3146, 2304, 1384, 3088, 1972, 560, 3952, 3696, 4018, 2432, 2672, 2416, 1860, 3808, 2348, 72]).1 > 0 := by decide +kernel
theorem t7 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [874, 2336, 248, 2224, 2036, 2592, 2256, 336, 3730, 3728, 1360, 192, 780, 1216, 1996, 1016]).1 > 0 := by decide +kernel
theorem t8 : (levelBound2 (natBase 2 12) 12 16 7 (pascalRows 16 [1]) [2762, 1440, 1784, 2976, 2532, 288, 2656, 512, 2482, 1328, 2288, 1072, 2588, 1904, 3236, 504]).1 > 0 := by decide +kernel
theorem t9 : (levelBound2 (natBase 2 12) 12 16 1 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t10 : (levelBound2 (natBase 2 12) 12 16 2 (pascalRows 16 [1]) [3866, 2128, 1136, 3136, 2684, 3184, 3200, 2272, 342, 3632, 3864, 3424, 3960, 4048, 4092, 4048]).1 > 0 := by decide +kernel
theorem t11 : (levelBound2 (natBase 2 12) 12 16 6 (pascalRows 16 [1]) [3226, 1712, 2760, 1200, 1716, 1664, 3920, 2768, 2194, 304, 3976, 800, 388, 2880, 3172, 3328]).1 > 0 := by decide +kernel
theorem t12 : (levelBound2 (natBase 2 12) 12 16 7 (pascalRows 16 [1]) [1914, 240, 888, 3056, 1908, 3392, 608, 416, 3746, 1056, 2704, 256, 1516, 2912, 780, 720]).1 > 0 := by decide +kernel
theorem t13 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [122, 3600, 1320, 1936, 4084, 1552, 1040, 3008, 2706, 2896, 1488, 3408, 1220, 48, 2636, 4000]).1 > 0 := by decide +kernel
theorem t14 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [3226, 1712, 2760, 1200, 1716, 1664, 3920, 2768, 2194, 304, 3976, 800, 388, 2880, 3172, 3328]).1 > 0 := by decide +kernel
theorem t15 : (levelBound2 (natBase 2 12) 12 16 6 (pascalRows 16 [1]) [730, 1488, 2600, 928, 996, 448, 3184, 2464, 3362, 2592, 552, 3280, 3588, 3952, 828, 336]).1 > 0 := by decide +kernel
theorem t16 : (levelBound2 (natBase 2 12) 12 16 7 (pascalRows 16 [1]) [1594, 1008, 1976, 2560, 2436, 2848, 512, 2192, 2290, 2080, 2592, 176, 1580, 2944, 2788, 2608]).1 > 0 := by decide +kernel
theorem t17 : (levelBound2 (natBase 2 12) 12 16 3 (pascalRows 16 [1]) [3226, 1712, 2760, 1200, 1716, 1664, 3920, 2768, 2194, 304, 3976, 800, 388, 2880, 3172, 3328]).1 > 0 := by decide +kernel
theorem t18 : (levelBound2 (natBase 2 12) 12 16 6 (pascalRows 16 [1]) [3466, 1824, 584, 1424, 868, 3312, 960, 2368, 2882, 3728, 2072, 2352, 700, 3216, 1324, 1264]).1 > 0 := by decide +kernel
theorem t19 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [3466, 1824, 584, 1424, 868, 3312, 960, 2368, 2882, 3728, 2072, 2352, 700, 3216, 1324, 1264]).1 > 0 := by decide +kernel
theorem t20 : (levelBound2 (natBase 2 12) 12 16 6 (pascalRows 16 [1]) [746, 2976, 2664, 2912, 2228, 1424, 2256, 2000, 1954, 3936, 4072, 3616, 396, 224, 3620, 3104]).1 > 0 := by decide +kernel
theorem t21 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [2442, 3200, 1624, 3232, 3924, 1936, 1504, 432, 658, 3008, 1968, 2960, 2228, 3984, 1516, 2496]).1 > 0 := by decide +kernel
theorem t22 : (levelBound2 (natBase 2 12) 12 16 16 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t23 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t24 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [426, 3504, 3432, 1568, 3956, 384, 2304, 3408, 3378, 176, 3904, 1968, 2228, 624, 2204, 552]).1 > 0 := by decide +kernel
theorem t25 : (levelBound2 (natBase 2 12) 12 16 10 (pascalRows 16 [1]) [2858, 3248, 1336, 3328, 564, 3232, 3680, 1152, 3474, 3200, 640, 1552, 1140, 1264, 4068, 552]).1 > 0 := by decide +kernel
theorem t26 : (levelBound2 (natBase 2 12) 12 16 3 (pascalRows 16 [1]) [10, 16, 8, 16, 4, 0, 0, 0, 2, 16, 0, 0, 4, 0, 4, 8]).1 > 0 := by decide +kernel
theorem t27 : (levelBound2 (natBase 2 12) 12 16 7 (pascalRows 16 [1]) [874, 2336, 248, 2224, 2036, 2592, 2256, 336, 3730, 3728, 1360, 192, 780, 1216, 1996, 1016]).1 > 0 := by decide +kernel
theorem t28 : (levelBound2 (natBase 2 12) 12 16 8 (pascalRows 16 [1]) [3146, 2304, 1384, 3088, 1972, 560, 3952, 3696, 4018, 2432, 2672, 2416, 1860, 3808, 2348, 72]).1 > 0 := by decide +kernel
theorem t29 : (levelBound2 (natBase 2 12) 12 16 5 (pascalRows 16 [1]) [874, 2336, 248, 2224, 2036, 2592, 2256, 336, 3730, 3728, 1360, 192, 780, 1216, 1996, 1016]).1 > 0 := by decide +kernel
