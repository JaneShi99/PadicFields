import Lab.TravU
open Enumeration
theorem k1 : (child (grBase 2 10 [1, 1]) 10 8 [[0, 2], [16, 0], [16, 4], [0, 0], [0, 0], [0, 8], [0, 0], [8, 0]] 8 [0, 1]).isSome = true := by decide +kernel
