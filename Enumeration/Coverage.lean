import Enumeration.Pairs

/-!
# Which pairs the table covers

`table_complete` says that every row of `Enumeration.table` is a complete list; it does not say
which rows there are. Here:

* `allPairs`: the pairs `(n, p)` of the LMFDB's tables of `p`-adic fields, the degrees `1` to
  `23` for each prime below `200`, prime by prime; `mem_allPairs`, `length_allPairs` (1,058).
* `tableKeys`: the pairs `(n, p)` of the rows of a table.
* `nativePairs`: the 16 pairs with a wild class that is too large for the kernel.
* `tableKeys_table`: the rows of `table` are those of the pairs of `allPairs` that are not in
  `nativePairs`, each once, in the order of `allPairs`.
* `perm_allPairs`: with `nativePairs` these are all the pairs, each once. The library
  `EnumerationNative` uses it for the table of all the pairs.

The kernel computes only with the pairs: the lists of fields of the rows are not evaluated.
-/

namespace Enumeration

/-- The primes below `200`. -/
def primesBelow200 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199]

theorem mem_primesBelow200 {p : ℕ} : p ∈ primesBelow200 ↔ p.Prime ∧ p < 200 := by
  constructor
  · intro h
    simp only [primesBelow200, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      norm_num
  · rintro ⟨hp, hlt⟩
    interval_cases p <;> first
      | (simp only [primesBelow200]; decide)
      | exact absurd hp (by norm_num)

/-- The pairs `(n, p)` of the LMFDB's tables: the degrees `1` to `23` for each prime below
`200`, prime by prime. -/
def allPairs : List (ℕ × ℕ) :=
  primesBelow200.flatMap fun p => (List.range 23).map fun i => (i + 1, p)

theorem mem_allPairs {n p : ℕ} : (n, p) ∈ allPairs ↔ (1 ≤ n ∧ n ≤ 23) ∧ p.Prime ∧ p < 200 := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    ← mem_primesBelow200]
  constructor
  · rintro ⟨q, hq, i, hi, rfl, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hq⟩
  · rintro ⟨⟨h1, h23⟩, hp⟩
    exact ⟨p, hp, n - 1, by omega, by omega, rfl⟩

theorem length_allPairs : allPairs.length = 1058 := by decide +kernel

/-- The pairs `(n, p)` of the rows of a table. -/
def tableKeys (t : List (ℕ × ℕ × List (List Entry))) : List (ℕ × ℕ) :=
  t.map fun r => (r.1, r.2.1)

/-- The pairs with a wild class that is too large for the kernel, prime by prime. They are not
in `table`; the library `EnumerationNative` treats them. -/
def nativePairs : List (ℕ × ℕ) :=
  [(12, 2), (16, 2), (18, 2), (20, 2), (22, 2), (15, 3), (18, 3), (21, 3), (15, 5), (20, 5),
    (14, 7), (21, 7), (22, 11), (17, 17), (19, 19), (23, 23)]

/-- **The rows of `table`**: one for each pair of `allPairs` that is not in `nativePairs`, in the
order of `allPairs`. -/
theorem tableKeys_table :
    tableKeys table = allPairs.filter fun k => !nativePairs.contains k := by
  decide +kernel

/-- The pairs of `table` and `nativePairs` are all the pairs, each once. -/
theorem perm_allPairs :
    ((allPairs.filter fun k => !nativePairs.contains k) ++ nativePairs).Perm allPairs := by
  decide +kernel

end Enumeration
