import Cartan.Spec.folded_gate_height_exp_strip_control
import Cartan.Lib.FoldedUniformRadiusJet
import Cartan.Lib.FoldedUniformSignedBox

open Set

namespace Cartan.Proof

theorem folded_gate_height_exp_strip_control : Cartan.Spec.folded_gate_height_exp_strip_control := by
  intro moving rows param positive sectionMap tube cap buffer heights signed smooth jets upper _
  obtain ⟨bound, nonneg, partials⟩ :=
    FoldedUniformRadiusJet.uniform_partials positive tube rows cap buffer (upper + 1)
  let constant : NNReal := ⟨bound, nonneg⟩
  refine ⟨((4 * constant : NNReal) : ℝ), NNReal.coe_nonneg _, ?_⟩
  intro index first second left right firstLe secondLe leftMem rightMem
  have lip := FoldedUniformSignedBox.fourfold_bound constant (signed index).continuousHeight
    (smooth index) (signed index).odd (partials _ (jets index))
  have member (time label : ℝ) (timeLe : Real.exp time ≤ upper) (valid : label ∈ SharpContinuation.labels) :
      (Real.exp time, label) ∈ Ioo (0 : ℝ) (upper + 1) ×ˢ SharpContinuation.labels :=
    ⟨⟨Real.exp_pos _, timeLe.trans_lt (lt_add_one _)⟩, valid⟩
  have estimate := lip.dist_le_mul _ (member first left firstLe leftMem) _ (member second right secondLe rightMem)
  simp only [Real.log_exp, Prod.dist_eq, Real.dist_eq] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
    (NNReal.coe_nonneg _))

end Cartan.Proof
