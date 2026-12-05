import Cartan.Defs
import Cartan.Lib.FoldedBindingDisk
import Cartan.Lib.FoldedRadialRowModel

namespace Cartan.Spec

/-- The radial powers cancel the denominators of the odd angular polynomials. The full seed and row angle is represented on the matrix disk by a smooth function with zero value and differential at the origin. -/
def folded_binding_matrix_angle_jet : Prop :=
  ∀ (data : Cartan.MovingData) (rows : Cartan.Folded.BandRows), (∃ quotient : Fin 96 → Polynomial ℝ, ∀ band : Fin 96, ∀ value ∈ Set.Icc (0 : ℝ) (Cartan.clampedKnot 512 14 / 2), rows band value = value ^ (3 * band.val) * (quotient band).eval value) → ∃ angle : Cartan.Vec 5 → ℝ, ContDiffAt ℝ Cartan.Round.smoothOrder angle 0 ∧ angle 0 = 0 ∧ fderiv ℝ angle 0 = 0 ∧ Cartan.FoldedBindingDisk.Agrees angle (fun beta label _ => Cartan.FoldedRadialRowModel.angle data (Cartan.FoldedRadialRowModel.rowState rows (Real.sin beta ^ 2) label))

end Cartan.Spec
