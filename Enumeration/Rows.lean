/-!
# Lists of numbers written as text

The lists of polynomials that are too long for a literal of Lean (`nov-19.md`, section 27) are
written as text: one polynomial on a line, its numbers in decimal, separated by single spaces.
The functions here read such a text. They are compiled like the checker, and used only by the
files of `EnumerationNative`.

For a class with residue degree `f > 1` a coefficient is a code, a list of `f` numbers, and the
codes of a line are separated by `;`.

A statement about a list read from a text is a statement about what these functions return on
it. They do not check the text: the static check `classOK` checks every polynomial of the list.
-/

namespace Enumeration

/-- The numbers of a line: decimal, separated by single spaces. -/
def decodeLine (s : String) : List Nat := (s.splitOn " ").map String.toNat!

/-- The rows of a text, one row on a line. -/
def decodeRows (s : String) : List (List Nat) := (s.splitOn "\n").map decodeLine

/-- The numbers of a text of several lines, in order. -/
def decodeNums (s : String) : List Nat := (decodeRows s).flatten

/-- The rows of a text whose rows are lists of codes, the codes of a row separated by `;`. -/
def decodeCodeRows (s : String) : List (List (List Nat)) :=
  (s.splitOn "\n").map fun l => (l.splitOn ";").map decodeLine

end Enumeration
