import Cartan.Lib.FoldedTubeMetricRank
import Cartan.Lib.FoldedVolumeAngularFrame
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedFinePrescribedVolume

open Folded FoldedCenterPreparation SharpContinuation FoldedTubeDualCoordinate

theorem buffered_metric {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {param time label height : ℝ} (nonneg : 0 ≤ param) (member : label ∈ Ioo 0 (Real.pi / 6))
    (small : |height| ≤ 1 / 2 ^ 18) :
    (tubeMetric (sectionSlice sectionMap) param (BindingCayleyColumns.center time label height)).PosDef := by
  obtain ⟨smooth, immersed, unit, orthogonal⟩ := FoldedVolumeAngularFrame.angular_frame buffer time member small
  apply FoldedTubeMetricRank.posDef (by unfold timeRate; positivity) smooth _
    (FoldedVolumeAngularFrame.positive_gaps buffer time member small)
  intro first second relation
  let ray := heightVelocity (sectionSlice sectionMap) time label height
  have pair := congrArg (fun vec : Vec 3 => ⟪vec, ray⟫_ℝ) relation
  change ⟪_ + _, ray⟫_ℝ = ⟪0, ray⟫_ℝ at pair
  have self : ⟪ray, ray⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖ray‖ = 1 from unit, one_pow]
  have secondZero : second = 0 := by
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at pair
    change first * ⟪deriv (fun arg => parallelSlice (sectionSlice sectionMap) time arg height) label, ray⟫_ℝ +
      second * ⟪ray, ray⟫_ℝ = 0 at pair
    change ⟪deriv (fun arg => parallelSlice (sectionSlice sectionMap) time arg height) label, ray⟫_ℝ = 0 at orthogonal
    simpa only [orthogonal, self, mul_zero, zero_add, mul_one] using pair
  rw [secondZero, zero_smul, add_zero] at relation
  exact ⟨(smul_eq_zero.mp relation).resolve_right immersed, secondZero⟩

theorem smallVolumeDerivative_of_buffer {moving : MovingData} {dim : ℕ} {rows : BandRows}
    {force : Vec (dim + 6) → ℝ} {tolerance : ℝ} (paramNonneg : 0 ≤ parameter dim)
    (positive : 0 ≤ tolerance) (small : tolerance ≤ 1 / 65536) (ready : preparedCenter moving dim tolerance rows force)
    (buffer : SectionBuffer (roundSection moving rows)) : SmallVolumeDerivative dim (roundSection moving rows) force := by
  obtain ⟨_, _, _, _, _, _, _, error⟩ := ready
  intro axis axisUnit time label inside height gate
  have tubeHeight : |height| ≤ 1 / 2 ^ 18 := gate.trans (by norm_num)
  have gradient := (error axis axisUnit time label height inside (gate.trans (by norm_num))).2.2
  exact derivative_bound_of_metric positive small (buffered_metric buffer paramNonneg inside tubeHeight)
    (FoldedVolumeAngularFrame.angular_frame buffer time inside tubeHeight).2.2.1 gradient

theorem fine_smallVolumeDerivative (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) :
    FineCenters moving dim (fun rows force => SmallVolumeDerivative dim (roundSection moving rows) force) := by
  obtain ⟨allowed, positive, stable⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let accuracy : ℝ := min allowed (1 / 65536)
  have good : 0 < accuracy := lt_min positive (by norm_num)
  refine ⟨accuracy, good, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving (parameter dim)) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving (parameter dim)) rows allowed := fun band order orderLe value interior =>
    ((ready.1 band).2.2 order orderLe value interior).trans_le (min_le_left ..)
  have castDim : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have nonnegative : 0 ≤ parameter dim := div_nonneg (by norm_num) (by linarith)
  exact smallVolumeDerivative_of_buffer nonnegative good.le (min_le_right ..) ready (stable rows caps close)

end Cartan.FoldedFinePrescribedVolume
