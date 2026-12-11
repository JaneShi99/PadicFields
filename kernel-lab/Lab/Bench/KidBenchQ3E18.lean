import Enumeration.Checker
open Enumeration
set_option maxRecDepth 100000

theorem kid0 : (child (natBase 3 8) 8 18 [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 9 1).isSome = true := by decide +kernel
theorem kid1 : (child (natBase 3 8) 8 18 [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 9 2).isSome = true := by decide +kernel
theorem kid2 : (child (natBase 3 8) 8 18 [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 1).isSome = true := by decide +kernel
theorem kid3 : (child (natBase 3 8) 8 18 [192, 3321, 4374, 6129, 5508, 4374, 2727, 1242, 3645, 486, 4509, 2187, 135, 594, 0, 0, 0, 0] 6 2).isSome = true := by decide +kernel
theorem kid4 : (child (natBase 3 8) 8 18 [3972, 1458, 2187, 1836, 5103, 2187, 3240, 6183, 2187, 5265, 2808, 0, 6345, 297, 2916, 1053, 4752, 4374] 7 1).isSome = true := by decide +kernel
theorem kid5 : (child (natBase 3 8) 8 18 [3, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 2).isSome = true := by decide +kernel
