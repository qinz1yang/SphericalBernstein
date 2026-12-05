import Cartan.Lib.EquatorNormalVariation

noncomputable section

namespace Cartan.Polar

def equatorFoot (dim : ℕ) (point : Cartan.Vec (dim + 6)) : Cartan.Vec (dim + 6) :=
  let horizontal := point - point (Fin.last (dim + 5)) • equatorUnitNormal dim point
  ‖horizontal‖⁻¹ • horizontal

def HasLocalEquatorFootInverse (dim : ℕ)
    (family : ℝ × Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6))
    (center : Cartan.Vec (dim + 6)) : Prop :=
  let base := Cartan.Round.inSpace (equator dim)
  let foot := equatorFoot dim
  ∃ inverse : ℝ × Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6),
    inverse (0, center) = center ∧
    ContDiffAt ℝ Cartan.Round.smoothOrder inverse (0, center) ∧
    (∀ᶠ arg in nhds ((0 : ℝ), center),
      inverse arg ∈ base ∧ foot (family (arg.1, inverse arg)) = foot arg.2) ∧
    ∀ᶠ arg in nhds ((0 : ℝ), center),
      arg.2 ∈ base → inverse (arg.1, foot (family arg)) = arg.2

end Cartan.Polar
