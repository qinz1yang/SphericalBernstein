import Cartan.Defs
import Cartan.Lib.BindingDiagonalTrace

namespace Cartan.Spec

/-- Invert the matrix projection of an equivariant disk chart with positive scalar differential. Every regular source sample in a common small cap has distinct physical eigenvalues and is an orientation-preserving local parametrization of the resulting height graph. -/
def cartan_binding_disk_inverse_graph : Prop :=
  ∀ (physical : Cartan.Field (Cartan.Vec 4)) (scale : ℝ), 0 < scale → ∀ chart : Cartan.Vec 2 → Cartan.Vec 4, Cartan.BindingDiagonalTrace.DiskParam physical scale chart → ∃ radius > (0 : ℝ), ∃ height : Cartan.Vec 2 → ℝ, Cartan.BindingDiagonalTrace.SignedScalar radius height ∧ ∀ small > (0 : ℝ), ∃ cap > (0 : ℝ), ∀ beta ∈ Set.Ioo 0 cap, ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), let point := Cartan.BindingDiagonalTrace.planePart (physical beta label); ‖point‖ < small ∧ Cartan.BindingDiagonalTrace.regularPair point ∧ Cartan.BindingDiagonalTrace.GraphSample physical height beta label

end Cartan.Spec
