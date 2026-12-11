import Enumeration.Checker
open Enumeration
set_option maxRecDepth 100000

theorem kid0 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 1).isSome = true := by decide +kernel
theorem kid1 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 2).isSome = true := by decide +kernel
theorem kid2 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 3).isSome = true := by decide +kernel
theorem kid3 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 4).isSome = true := by decide +kernel
theorem kid4 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 5).isSome = true := by decide +kernel
theorem kid5 : (child (natBase 7 6) 6 21 [112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 21, 0] 3 6).isSome = true := by decide +kernel
