import Lab.Packed
open Enumeration
set_option maxRecDepth 100000

theorem pk0 : Lab.Pk.childOK 5 6 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 1 [7630, 0, 0, 0, 0, 4375, 0, 0, 0, 0, 10200, 0, 0, 0, 0, 200, 0, 0, 0, 0] = true := by decide +kernel
theorem pk1 : Lab.Pk.childOK 5 6 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 2 [130, 0, 0, 0, 0, 5750, 0, 0, 0, 0, 6425, 0, 0, 0, 0, 1600, 0, 0, 0, 0] = true := by decide +kernel
theorem pk2 : Lab.Pk.childOK 5 6 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 3 [14505, 0, 0, 0, 0, 4750, 0, 0, 0, 0, 4300, 0, 0, 0, 0, 5400, 0, 0, 0, 0] = true := by decide +kernel
theorem pk3 : Lab.Pk.childOK 5 6 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 4 [5130, 0, 0, 0, 0, 9250, 0, 0, 0, 0, 700, 0, 0, 0, 0, 12800, 0, 0, 0, 0] = true := by decide +kernel
theorem pk4 : Lab.Pk.childOK 5 6 [8505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 1 [3630, 0, 0, 0, 0, 6250, 0, 0, 0, 0, 6450, 0, 0, 0, 0, 12075, 0, 0, 0, 0] = true := by decide +kernel
theorem pk5 : Lab.Pk.childOK 5 6 [8505, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5 2 [11755, 0, 0, 0, 0, 12625, 0, 0, 0, 0, 7050, 0, 0, 0, 0, 2850, 0, 0, 0, 0] = true := by decide +kernel
