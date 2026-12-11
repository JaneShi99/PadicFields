import Enumeration.RuleC
open Enumeration
set_option maxRecDepth 100000

theorem t0 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t1 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t2 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t3 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [192, 3321, 4374, 6129, 5508, 4374, 2727, 1242, 3645, 486, 4509, 2187, 135, 594, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t4 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [3972, 1458, 2187, 1836, 5103, 2187, 3240, 6183, 2187, 5265, 2808, 0, 6345, 297, 2916, 1053, 4752, 4374]).1 > 0 := by decide +kernel
theorem t5 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t6 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [1164, 2835, 4374, 1323, 1296, 2187, 6534, 5616, 5832, 1377, 1728, 4374, 2160, 2376, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t7 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [4944, 2187, 2187, 1485, 1944, 4374, 1701, 1809, 2187, 2187, 270, 4374, 3267, 5481, 729, 648, 1242, 2187]).1 > 0 := by decide +kernel
theorem t8 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [5673, 0, 0, 0, 0, 0, 0, 2808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t9 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [5133, 6399, 4374, 3213, 4212, 4374, 6372, 4509, 5832, 5832, 918, 2187, 5967, 2727, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t10 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [894, 729, 2187, 3294, 5832, 2187, 3240, 4428, 2187, 1863, 1161, 0, 4887, 2457, 729, 1053, 2133, 4374]).1 > 0 := by decide +kernel
theorem t11 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [165, 5103, 4941, 2673, 4374, 2997, 324, 5211, 0, 2511, 594, 5832, 3996, 6507, 6507, 1134, 1404, 1269]).1 > 0 := by decide +kernel
theorem t12 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [165, 5103, 4941, 2673, 4374, 2997, 324, 5211, 0, 2511, 594, 5832, 3996, 6507, 6507, 1134, 1404, 1269]).1 > 0 := by decide +kernel
theorem t13 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [5673, 0, 0, 0, 0, 0, 0, 2808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t14 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [6105, 1782, 4374, 2052, 1377, 2187, 1431, 135, 1458, 405, 4752, 4374, 3618, 4347, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t15 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [1866, 4374, 2187, 4401, 5346, 4374, 6075, 2241, 2187, 3402, 4023, 4374, 3996, 3591, 5103, 648, 4509, 2187]).1 > 0 := by decide +kernel
theorem t16 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [3, 54, 27, 18, 54, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 18]).1 > 0 := by decide +kernel
theorem t17 : (levelBound2 (natBase 3 8) 8 18 8 (pascalRows 18 [1]) [6, 18, 9, 3, 18, 18, 0, 0, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t18 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t19 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t20 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t21 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [192, 3321, 4374, 6129, 5508, 4374, 2727, 1242, 3645, 486, 4509, 2187, 135, 594, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t22 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [3972, 1458, 2187, 1836, 5103, 2187, 3240, 6183, 2187, 5265, 2808, 0, 6345, 297, 2916, 1053, 4752, 4374]).1 > 0 := by decide +kernel
theorem t23 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t24 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [1164, 2835, 4374, 1323, 1296, 2187, 6534, 5616, 5832, 1377, 1728, 4374, 2160, 2376, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t25 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [4944, 2187, 2187, 1485, 1944, 4374, 1701, 1809, 2187, 2187, 270, 4374, 3267, 5481, 729, 648, 1242, 2187]).1 > 0 := by decide +kernel
theorem t26 : (levelBound2 (natBase 3 8) 8 18 3 (pascalRows 18 [1]) [5673, 0, 0, 0, 0, 0, 0, 2808, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t27 : (levelBound2 (natBase 3 8) 8 18 6 (pascalRows 18 [1]) [5133, 6399, 4374, 3213, 4212, 4374, 6372, 4509, 5832, 5832, 918, 2187, 5967, 2727, 0, 0, 0, 0]).1 > 0 := by decide +kernel
theorem t28 : (levelBound2 (natBase 3 8) 8 18 7 (pascalRows 18 [1]) [894, 729, 2187, 3294, 5832, 2187, 3240, 4428, 2187, 1863, 1161, 0, 4887, 2457, 729, 1053, 2133, 4374]).1 > 0 := by decide +kernel
theorem t29 : (levelBound2 (natBase 3 8) 8 18 9 (pascalRows 18 [1]) [165, 5103, 4941, 2673, 4374, 2997, 324, 5211, 0, 2511, 594, 5832, 3996, 6507, 6507, 1134, 1404, 1269]).1 > 0 := by decide +kernel
