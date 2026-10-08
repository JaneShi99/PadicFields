import GeneralMassFormula.EmbeddingCount
import GeneralMassFormula.LocalFieldExtension
import GeneralMassFormula.DegreeFormula
import GeneralMassFormula.BaseCompatibility
import GeneralMassFormula.Unramified
import GeneralMassFormula.Tower
import GeneralMassFormula.Discriminant
import GeneralMassFormula.DiscriminantTower
import GeneralMassFormula.DiscriminantScaling
import GeneralMassFormula.Transport
import GeneralMassFormula.Partition
import GeneralMassFormula.QuadraticTest
import GeneralMassFormula.Completeness

/-!
# The general mass formula for extensions of a local field

Root module of the `GeneralMassFormula` library: the derivation, from the imported totally
ramified mass formula of `MassFormula`, of the mass of the `(e, f)` partition of the extensions of
a nonarchimedean local field,

`∑ 1 / (w_K(E) q^{d_K(E)}) = 1 / (f q^{f(e−1)})`,

over `K`-isomorphism classes. The plan, step table and risk notes are in `current-milestone.md`
at the project root; each step lands as one file `GeneralMassFormula/<Step>.lean`, imported here.
The quadratic example over `ℚ₃` stays in the `PadicFields` library and is the test case (G6).
-/
