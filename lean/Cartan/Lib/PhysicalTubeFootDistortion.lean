import Cartan.Lib.PhysicalTubeRayVariation
import Cartan.Lib.TransverseRayEstimates

noncomputable section

open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff NNReal

namespace Cartan.PhysicalTubeFootDistortion

open PhysicalChordGauge PhysicalDistanceBochnerForms PhysicalDistanceHomotopy
open PhysicalSlabGaugeSamples PhysicalTubeRayVariation

variable {amb dim : ℕ}

def tangentPart (point vec : Vec amb) := vec - ⟪point, vec⟫_ℝ • point

theorem tangent_perp {point : Vec amb} (unit : ‖point‖ = 1) (vec : Vec amb) :
    ⟪point, tangentPart point vec⟫_ℝ = 0 := by
  simp [tangentPart, inner_sub_right, real_inner_smul_right, unit]

theorem tangent_norm {point : Vec amb} (unit : ‖point‖ = 1) (vec : Vec amb) :
    ‖tangentPart point vec‖ ≤ ‖vec‖ := by
  have square := norm_sub_sq_real vec (⟪point, vec⟫_ℝ • point)
  rw [norm_smul, Real.norm_eq_abs, unit, mul_one, sq_abs, real_inner_smul_right,
    real_inner_comm point vec] at square
  change ‖vec - ⟪point, vec⟫_ℝ • point‖ ≤ _
  nlinarith [norm_nonneg vec, sq_nonneg ⟪point, vec⟫_ℝ]

def radialFix (point : Vec amb) := ((3 - ⟪point, point⟫_ℝ) / 2) • point

theorem radialFix_regular : ContDiff ℝ 2 (radialFix (amb := amb)) :=
  ((contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)).div_const 2).smul contDiff_id

theorem radialFix_unit {point : Vec amb} (unit : ‖point‖ = 1) : radialFix point = point := by
  norm_num [radialFix, unit]

theorem radialFix_rate {point : Vec amb} (unit : ‖point‖ = 1) (vec : Vec amb) :
    fderiv ℝ radialFix point vec = tangentPart point vec := by
  have sample := hasFDerivAt_id (𝕜 := ℝ) point
  have calcRate := ((((hasFDerivAt_const (3 : ℝ) point).sub (sample.inner ℝ sample)).mul
    (hasFDerivAt_const (2 : ℝ)⁻¹ point)).smul sample).fderiv
  have eqn := congrArg (fun op : Vec amb →L[ℝ] Vec amb => op vec) calcRate
  simp only [Pi.mul_def, Pi.sub_def, id_eq, ← div_eq_mul_inv] at eqn
  refine eqn.trans ?_
  simp [tangentPart, unit, real_inner_comm point vec, fderivInnerCLM_apply] <;> module

def sphereFoot (field : Vec amb → ℝ) (point : Vec amb) :=
  Real.cos (field point) • point - Real.sin (field point) • tangentPart point (gradient field point)

def extension (field : Vec amb → ℝ) := sphereFoot field ∘ radialFix

theorem sphereFoot_regular {field : Vec amb → ℝ} (regular : ContDiff ℝ 3 field) : ContDiff ℝ 2 (sphereFoot field) := by
  have low := regular.of_le (show (2 : ℕ∞ω) ≤ 3 by decide)
  have grad := gradient_regular regular
  exact (low.cos.smul contDiff_id).sub (low.sin.smul (grad.sub ((contDiff_id.inner ℝ grad).smul contDiff_id)))

theorem sphereFoot_rate {field : Vec amb → ℝ} (regular : ContDiff ℝ 3 field) {point : Vec amb}
    (ortho : ⟪point, gradient field point⟫_ℝ = 0) (vec : Vec amb) :
    fderiv ℝ (sphereFoot field) point vec =
      Real.cos (field point) • tangentPart (gradient field point) vec -
      Real.sin (field point) • tangentPart point (fderiv ℝ (gradient field) point vec) := by
  have scalar := (regular.differentiable (by decide) point).hasFDerivAt
  have grad := ((gradient_regular regular).differentiable (by decide) point).hasFDerivAt
  have pos := hasFDerivAt_id (𝕜 := ℝ) point
  have law := ((scalar.cos.smul pos).sub (scalar.sin.smul (grad.sub ((pos.inner ℝ grad).smul pos)))).fderiv
  have eqn := congrArg (fun op : Vec amb →L[ℝ] Vec amb => op vec) law
  refine eqn.trans ?_
  have reverse : ⟪gradient field point, point⟫_ℝ = 0 := (real_inner_comm _ _).trans ortho
  simp [tangentPart, ortho, reverse, ← inner_gradient_left, real_inner_comm (gradient field point) vec, fderivInnerCLM_apply] <;> module

theorem paired_gradient_rate {field : Vec amb → ℝ} (regular : ContDiff ℝ 3 field) (point left right : Vec amb) :
    ⟪fderiv ℝ (gradient field) point left, right⟫_ℝ = fderiv ℝ (fderiv ℝ field) point left right := by
  let inverse := (InnerProductSpace.toDual ℝ (Vec amb)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have equal := (inverse.hasFDerivAt.comp point ((regular.fderiv_right (m := 2) (by decide)).differentiable (by decide) point).hasFDerivAt).fderiv
  change ⟪fderiv ℝ (inverse ∘ fderiv ℝ field) point left, right⟫_ℝ = _
  rw [equal]
  exact InnerProductSpace.toDual_symm_apply

variable {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)} {distance height : Height dim}

theorem extension_plot (tube : PhysicalSignedTube.SignedTube dim center normal) (coord : TubeCoordinate dim center normal distance)
    {base : Vec (dim + 6)} (mem : base ∈ baseSet dim center) (short : |height base| < 1 / 4096) :
    extension distance (plot normal height base) = base := by
  have unitBase : ‖base‖ = 1 := by obtain ⟨target, _, rfl⟩ := mem; exact norm_eq_of_mem_sphere target
  obtain ⟨unit, perp⟩ := tube.unit base mem
  have frame := TransverseRayEstimates.frame_inner unitBase unit perp (height base)
  have onSphere := NormalTube.norm_normalPoint unitBase unit perp (height base)
  have data := coord.2 base mem (height base) short
  simp only [extension, Function.comp_apply, radialFix_unit onSphere, sphereFoot, tangentPart, data.1, data.2,
    frame.2, zero_smul, sub_zero, foot_ray]

theorem local_lipschitz (tube : PhysicalSignedTube.SignedTube dim center normal) (coord : TubeCoordinate dim center normal distance)
    (leaf : LeafBounds dim center normal distance) {base : Vec (dim + 6)} (mem : base ∈ baseSet dim center)
    {angle : ℝ} (short : |angle| ≤ 1 / 320000) :
    let point := Round.normalPoint base (normal base) angle
    ∃ radius > 0, LipschitzOnWith (101 / 100 : ℝ≥0) (extension distance) (ball point radius) := by
  let point := Round.normalPoint base (normal base) angle
  let ray := Round.normalDirection base (normal base) angle
  have unitBase : ‖base‖ = 1 := by obtain ⟨target, _, rfl⟩ := mem; exact norm_eq_of_mem_sphere target
  obtain ⟨unitN, ortho⟩ := tube.unit base mem
  have unit : ‖point‖ = 1 := NormalTube.norm_normalPoint unitBase unitN ortho _
  obtain ⟨rayUnit, perp⟩ := TransverseRayEstimates.frame_inner unitBase unitN ortho angle
  obtain ⟨value, grad⟩ := coord.2 base mem angle (by linarith : |angle| < 1 / 4096)
  change distance point = angle at value
  change gradient distance point = ray at grad
  have reg := (sphereFoot_regular coord.1).comp radialFix_regular
  have diff := fderiv_comp point ((sphereFoot_regular coord.1).differentiable (by decide) _) (radialFix_regular.differentiable (by decide) point)
  have bound : ‖fderiv ℝ (extension distance) point‖ ≤ 1 + 68 / 320000 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro vec
    let horiz := tangentPart point vec
    let hess := fderiv ℝ (gradient distance) point horiz
    let tangent := tangentPart point hess
    have control := ((leaf base mem).2 angle short).2 horiz tangent (tangent_perp unit _) (tangent_perp unit _)
    have pairing : ⟪hess, tangent⟫_ℝ = ‖tangent‖ ^ 2 := by
      have obs : hess = tangent + ⟪point, hess⟫_ℝ • point := (sub_add_cancel ..).symm
      calc ⟪hess, tangent⟫_ℝ = ⟪tangent + ⟪point, hess⟫_ℝ • point, tangent⟫_ℝ := congrArg (fun arg => ⟪arg, tangent⟫_ℝ) obs
           _ = _ := by simp [inner_add_left, real_inner_smul_left, show ⟪point, tangent⟫_ℝ = 0 from tangent_perp unit _]
    change |fderiv ℝ (fderiv ℝ distance) point horiz tangent| ≤ shapeCap dim * ‖tangentPart ray horiz‖ * ‖tangentPart ray tangent‖ at control
    rw [← paired_gradient_rate coord.1] at control
    change |⟪hess, tangent⟫_ℝ| ≤ _ at control
    rw [pairing, abs_of_nonneg (sq_nonneg _)] at control
    have cap : shapeCap dim ≤ 68 := by unfold shapeCap; split <;> norm_num
    have capped : ‖tangent‖ ^ 2 ≤ (68 * ‖vec‖) * ‖tangent‖ := control.trans (by
      gcongr
      · exact (tangent_norm rayUnit horiz).trans (tangent_norm unit vec)
      · exact tangent_norm rayUnit tangent)
    have hbound : ‖tangent‖ ≤ 68 * ‖vec‖ := by
      by_cases zero : ‖tangent‖ = 0
      · rw [zero]; positivity
      · rw [pow_two] at capped; exact le_of_mul_le_mul_right capped (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))
    change ‖fderiv ℝ (sphereFoot distance ∘ radialFix) point vec‖ ≤ _
    rw [diff, ContinuousLinearMap.comp_apply, radialFix_unit unit, radialFix_rate unit, sphereFoot_rate coord.1
      (by simpa only [grad] using perp), grad, value]
    change ‖Real.cos angle • tangentPart ray horiz - Real.sin angle • tangent‖ ≤ _
    calc _ ≤ ‖Real.cos angle • tangentPart ray horiz‖ + ‖Real.sin angle • tangent‖ := norm_sub_le ..
         _ ≤ 1 * ‖vec‖ + (1 / 320000) * (68 * ‖vec‖) := by
          simp only [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
            ((tangent_norm rayUnit horiz).trans (tangent_norm unit vec)) (norm_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_sin_le_abs.trans short) hbound (norm_nonneg _) (by norm_num))
         _ = _ := by ring
  have continuousRate : Continuous (fun site => ‖fderiv ℝ (extension distance) site‖) :=
    (reg.continuous_fderiv (by decide)).norm
  obtain ⟨radius, positive, inside⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuousRate continuous_const).mem_nhds
    (show ‖fderiv ℝ (extension distance) point‖ < (101 / 100 : ℝ) by linarith))
  refine ⟨radius, positive, (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (fun site _ => reg.differentiable (by decide) site) ?_⟩
  intro site member
  exact_mod_cast (inside member).le

end Cartan.PhysicalTubeFootDistortion
