import Enumeration.Checker
open Enumeration
set_option maxRecDepth 100000

theorem kid0 : (child (natBase 5 6) 6 20 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 1).isSome = true := by decide +kernel
theorem kid1 : (child (natBase 5 6) 6 20 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 2).isSome = true := by decide +kernel
theorem kid2 : (child (natBase 5 6) 6 20 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 3).isSome = true := by decide +kernel
theorem kid3 : (child (natBase 5 6) 6 20 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 4).isSome = true := by decide +kernel
theorem kid4 : (child (natBase 5 6) 6 20 [8505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 1).isSome = true := by decide +kernel
theorem kid5 : (child (natBase 5 6) 6 20 [8505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 2).isSome = true := by decide +kernel
