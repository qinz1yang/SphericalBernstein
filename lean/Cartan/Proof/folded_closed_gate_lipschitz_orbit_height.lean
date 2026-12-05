import Cartan.Spec.folded_closed_gate_lipschitz_orbit_height
import Cartan.Lib.FoldedSourceDirectionLabel
import Cartan.Lib.FoldedBoundedRadiusHeight
import Cartan.Lib.FoldedHeightWallExtension
import Cartan.Lib.FoldedRadiusHeightGluing
import Cartan.Lib.FoldedBracketingCoefficients

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open FoldedDoubledRayAtlas AngularCylinder SharpContinuation

theorem folded_closed_gate_lipschitz_orbit_height : Cartan.Spec.folded_closed_gate_lipschitz_orbit_height := by
  intro moving dim lower param tube rows cap sectionMap buffer force stage _ surface height solution jet
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters lower).1
  obtain ⟨field, fieldLip, even, reads⟩ := FoldedRadiusHeightGluing.glue_boxes (height := height) (by
    intro top
    obtain ⟨bound, nonneg, control⟩ := FoldedBoundedRadiusHeight.partial_bounds_on_box
      positive tube rows cap buffer jet top
    exact FoldedHeightWallExtension.exists_box_extension nonneg solution.continuousHeight solution.smoothHeight
      solution.odd control)
  obtain ⟨angle, angleLip, _, angleReads⟩ := FoldedSourceDirectionLabel.exists_label
  let radial := fun time : ℝ => √param * Real.sinh time
  have radialNeg (time : ℝ) : radial (-time) = -radial time := by simp [radial]
  let lift : Point 5 → ℝ := fun point => field (radial point.1, angle (direction point.2))
  refine ⟨lift, ⟨?_, ?_⟩, ?_⟩
  · intro point
    change field (radial (-point.1), angle (direction point.2)) = field (radial point.1, angle (direction point.2))
    rw [radialNeg, even]
  · intro logq label valid rotation time atTime scale scalePos
    have unit : ‖sourceDirection rotation label‖ = 1 := FoldedSlabSpectralDistance.unit_direction ..
    have normalized : direction (scale • sourceDirection rotation label) = sourceDirection rotation label := by
      simp [direction, norm_smul, Real.norm_eq_abs, abs_of_pos scalePos, unit, scalePos.ne']
    have recover : radial |time| = Real.exp logq := by
      rw [atTime]
      simp only [radial, stripTime, ite_eq_right positive.ne', Real.sinh_arsinh]
      field_simp [(Real.sqrt_pos.mpr positive).ne']
    have same : field (radial time, label) = field (radial |time|, label) := by
      rcases le_total 0 time with pos | neg
      · rw [abs_of_nonneg pos]
      · rw [abs_of_nonpos neg, radialNeg, even]
    change field (radial time, angle (direction (scale • sourceDirection rotation label))) = _
    rw [normalized, angleReads _ valid, same, recover, reads _ (Real.exp_pos _) _ valid, Real.log_exp]
  · have dirLip : LocallyLipschitzOn puncturedBase (fun point : Point 5 => direction point.2) := by
      intro point nonzero
      have smooth : ContDiffAt ℝ ∞ (fun site : Point 5 => direction site.2) point :=
        FoldedRoundSectionRegularity.direction_smooth contDiffAt_snd nonzero
      obtain ⟨constant, patch, neighborhood, lip⟩ := (smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
      exact ⟨constant, patch, mem_nhdsWithin_of_mem_nhds neighborhood, lip⟩
    have radialLip : LocallyLipschitz radial :=
      (show ContDiff ℝ 1 radial by dsimp [radial]; fun_prop).locallyLipschitz
    have timeLip : LocallyLipschitz (fun site : puncturedBase => radial site.val.1) :=
      radialLip.comp (LipschitzWith.prod_fst.locallyLipschitz.comp (LipschitzWith.subtype_val puncturedBase).locallyLipschitz)
    exact locallyLipschitzOn_iff_restrict.mpr (fieldLip.comp (timeLip.prodMk (angleLip.locallyLipschitz.comp dirLip.restrict)))

end Cartan.Proof
