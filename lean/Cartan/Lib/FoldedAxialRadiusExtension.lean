import Cartan.Lib.FoldedAxialBarrierContact
import Cartan.Lib.FoldedBracketingAngular

noncomputable section

open Set Function
open scoped ContDiff NNReal

namespace Cartan.FoldedAxialRadiusExtension

open SharpContinuation FoldedAxialBarrierContact

theorem of_partial_bounds {height : Field ℝ} {bound : ℝ} (nonneg : 0 ≤ bound)
    (cont : ContinuousOn (uncurry height) (univ ×ˢ labels)) (smooth : ChamberSmooth height)
    (bounds : ∀ radius ∈ Ioo (0 : ℝ) 1, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      |derivAxis 0 height (Real.log radius) label / radius| ≤ bound ∧
      |derivAxis 1 height (Real.log radius) label| ≤ bound) :
    ∃ value : ℝ × ℝ → ℝ, ExtendsHeight height value := by
  let edge := Real.pi / 6
  let constant : ℝ≥0 := ⟨bound, nonneg⟩
  let pulled : ℝ × ℝ → ℝ := fun site => height (Real.log site.1) site.2
  have radial {label : ℝ} (hl : label ∈ Ioo 0 edge) :
      LipschitzOnWith constant (fun radius => pulled (radius, label)) (Ioo 0 1) := by
    apply (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun radius => derivAxis 0 height (Real.log radius) label / radius)
    · intro radius hr
      have timeDeriv : HasDerivAt (fun time => height time label)
          (derivAxis 0 height (Real.log radius) label) (Real.log radius) :=
        ((FoldedBracketingAngular.height_at smooth (Real.log radius) hl).comp
          (f := fun time : ℝ => (time, label)) (Real.log radius)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt
      simpa only [pulled, Function.comp_def, div_eq_mul_inv] using
        (timeDeriv.comp radius (Real.hasDerivAt_log hr.1.ne')).hasDerivWithinAt (s := Ioo 0 1)
    · intro radius hr
      change |derivAxis 0 height (Real.log radius) label / radius| ≤ bound
      exact (bounds radius hr label hl).1
  have angular {radius : ℝ} (hr : radius ∈ Ioo (0 : ℝ) 1) :
      LipschitzOnWith constant (fun label => pulled (radius, label)) (Ioo 0 edge) := by
    apply (convex_Ioo (0 : ℝ) edge).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := derivAxis 1 height (Real.log radius))
    · intro label hl
      exact (FoldedBracketingAngular.height_deriv smooth (Real.log radius) hl).hasDerivWithinAt
    · intro label hl
      change |derivAxis 1 height (Real.log radius) label| ≤ bound
      exact (bounds radius hr label hl).2
  have joint : LipschitzOnWith (constant + constant) pulled (Ioo 0 1 ×ˢ Ioo 0 edge) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro ⟨radius, label⟩ first ⟨other, angle⟩ second
    have across := (radial first.2).dist_le_mul radius first.1 other second.1
    have along := (angular second.1).dist_le_mul label first.2 angle second.2
    calc
      _ ≤ dist (pulled (radius, label)) (pulled (other, label)) +
          dist (pulled (other, label)) (pulled (other, angle)) := dist_triangle ..
      _ ≤ (constant : ℝ) * dist radius other + (constant : ℝ) * dist label angle := add_le_add across along
      _ ≤ _ := by
        rw [NNReal.coe_add, add_mul, Prod.dist_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) nonneg)
          (mul_le_mul_of_nonneg_left (le_max_right ..) nonneg)
  obtain ⟨value, lip, agree⟩ := joint.extend_real
  refine ⟨value, lip.continuous.continuousOn, ?_⟩
  intro time label inside
  have radiusMem : Real.exp time ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, inside.1.2.trans_lt (by norm_num)⟩
  have agreeOpen : EqOn (height time) (fun angle => value (Real.exp time, angle)) (Ioo 0 edge) := by
    intro angle ha
    simpa only [pulled, Real.log_exp] using agree (show (Real.exp time, angle) ∈ Ioo 0 1 ×ˢ Ioo 0 edge from ⟨radiusMem, ha⟩)
  have heightCont : ContinuousOn (height time) (Icc 0 edge) :=
    cont.comp (f := fun angle : ℝ => (time, angle)) (continuous_const.prodMk continuous_id).continuousOn
      (fun angle ha => ⟨mem_univ _, ⟨by dsimp [edge] at ha; linarith [ha.1, Real.pi_pos], ha.2⟩⟩)
  have valueCont : Continuous (fun angle => value (Real.exp time, angle)) :=
    lip.continuous.comp (continuous_const.prodMk continuous_id)
  have edgePos : 0 < edge := by dsimp [edge]; positivity
  exact (agreeOpen.of_subset_closure heightCont valueCont.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo edgePos.ne]) inside.2).symm

end Cartan.FoldedAxialRadiusExtension
