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
import GeneralMassFormula.Completeness

/-!
# The general mass formula for extensions of a local field

Root module of the `GeneralMassFormula` library: the derivation, from the imported totally
ramified mass formula of `MassFormula`, of the mass of the `(e, f)` partition of the extensions of
a nonarchimedean local field,

`∑ 1 / (w_K(E) q^{d_K(E)}) = 1 / (f q^{f(e−1)})`,

over `K`-isomorphism classes. Each step is one file `GeneralMassFormula/<Step>.lean`, imported
here; `Completeness.lean` adds the criterion "completeness from matching mass". The library builds
on the reusable local-field theory of `PadicFields` (`Invariants`, `AdicComplete`) and on the
imported `MassFormula`; it contains no case-specific objects and imports nothing from the `Cases`
library. The case `(p, n) = (3, 2)`, which tests the formula (G6) and derives the classification of
the quadratic extensions of `ℚ₃` from the mass `5/6`, is `Cases.Q3Deg2`.
-/
