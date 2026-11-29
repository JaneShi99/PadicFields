import Enumeration.Checker

/-!
# The check of a part of a trie

`trieOK Bs c e listed trie` is one computation of the kernel, and the memory it takes grows with
the list: 10 GB for the 2,835 polynomials of degree 21 over `ℚ_7`. For a long list the trie is
written in parts, and `Trie.partOK` is the check of one part: what `trieOK` computes, for a trie
that hangs below a path and holds a range of the list.

`Enumeration/TriePartsSpec.lean` puts the checks of the parts together (`trieOK_of_parts`).
This file has no proofs and imports only the checker.
-/

namespace Enumeration

variable {σ : Type}

/-- The check of a part of a trie. The trie `t` hangs at the end of `path` (the digits that lead
to it, the last one first) below a node with the bound `D`. Its bound is at most `D`, it is well
formed with the depth bound `f`, and its leaves are the listed polynomials number
`i, …, i + n - 1`, in the order of the list. -/
def Trie.partOK [BEq σ] (Bs : Base σ) (c e : Nat) (listed : List (List σ)) (D f : Nat)
    (path : List Nat) (i n : Nat) (t : Trie σ) : Bool :=
  t.maxD ≤ D && t.wf Bs e f path &&
    t.leaves f == expectedLeaves Bs c e i ((listed.drop i).take n)

end Enumeration
