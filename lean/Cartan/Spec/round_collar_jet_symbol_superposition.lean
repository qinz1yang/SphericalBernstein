import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- Substitution of the ambient height two-jet into a smooth finite-dimensional function, followed by the collar cutoff extension, is C¹ into the ambient order-zero Hölder space. The extension depends only on the sampled values on the surface. -/
def round_collar_jet_symbol_superposition : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (time : ℝ) (symbol : Cartan.RoundGraphDefect.JetSymbol (dim + 6)) (values : ℝ × collar.sections 2 → Cartan.Vec (dim + 6) → ℝ), ContDiff ℝ Cartan.Round.smoothOrder symbol → (∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Set.EqOn (Cartan.RoundGraphDefect.sample symbol pair.1 (collar.rep pair.2)) (values pair) (Cartan.Round.inSpace surface)) → ∃ ambient : ℝ × collar.sections 2 → Cartan.PhysicalHolderJetBounds.Ambient dim 0, ContDiffAt ℝ 1 ambient (time, 0) ∧ ∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), ∀ point, Cartan.PhysicalHolderJetBounds.valueMap (ambient pair) point = collar.cutoff point * values pair (collar.foot point)

end Cartan.Spec
