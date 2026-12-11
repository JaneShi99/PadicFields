import Lab.TravU
open Enumeration
theorem k1 : (child (grBase 2 8 [0, 0, 1, 0, 1]) 8 4 [[0, 0, 0, 0, 10], [0, 8, 8, 0, 8], [4, 4, 4, 4, 4], [4, 4, 4, 4, 4]] 3 [1, 1, 1, 1, 1]).isSome = true := by decide +kernel
theorem k2 : (child (grBase 2 8 [0, 0, 1, 0, 1]) 8 4 [[0, 0, 0, 0, 10], [0, 8, 8, 0, 8], [4, 4, 4, 4, 4], [4, 4, 4, 4, 4]] 2 [0, 0, 0, 0, 1]).isSome = true := by decide +kernel
