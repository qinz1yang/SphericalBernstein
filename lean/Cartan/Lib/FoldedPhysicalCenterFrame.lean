import Cartan.Lib.FoldedClosedVolumeRatio

noncomputable section

open Set Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedPhysicalCenterFrame

open Folded FoldedCenterPreparation FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedPhysicalParallelCoordinates
open FoldedRoundSectionRegularity FoldedCompactChartRecovery FoldedAxialRowCoordinates

theorem coordinate_smooth {param axis : ℝ} (hp : 0 < param) (bound : axis ^ 2 < 1) : ContDiffAt ℝ ∞ (coordinate param) axis := by
  have positive := add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr bound)) (sq_nonneg axis)
  have nz := positive.ne'
  have root := (Real.sqrt_pos.mpr positive).ne'
  unfold coordinate denominator
  fun_prop (disch := assumption)

theorem pack_smooth {param : ℝ} (hp : 0 < param) {p : ℝ × Vec 3} (bound : p.1 ^ 2 < 1) : ContDiffAt ℝ ∞ (pack param) p := by
  have axial := (coordinate_smooth hp bound).comp (f := Prod.fst) p contDiffAt_fst
  have rad : ContDiffAt ℝ ∞ (fun arg : ℝ × Vec 3 => √(1 - coordinate param arg.1 ^ 2)) p :=
    (contDiffAt_const.sub (axial.pow 2)).sqrt (sub_pos.mpr (coordinate_sq_lt hp bound)).ne'
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact rad.mul ((contDiffAt_piLp 2).mp contDiffAt_snd 0)
  · exact rad.mul ((contDiffAt_piLp 2).mp contDiffAt_snd 1)
  · exact axial
  · exact rad.mul ((contDiffAt_piLp 2).mp contDiffAt_snd 2)

theorem pack_injective_deriv {param : ℝ} (hp : 0 < param) {p : ℝ × Vec 3} (bound : p.1 ^ 2 < 1) :
    Injective (fderiv ℝ (pack param) p) := by
  have near : unpack param ∘ pack param =ᶠ[𝓝 p] id := by
    filter_upwards [(isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound] with q hq using unpack_pack hp q hq
  have du := (unpack_smooth hp (pack param p) (coordinate_sq_lt hp bound)).differentiableAt (by simp)
  have dp := (pack_smooth hp bound).differentiableAt (by simp)
  have eq := near.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p du dp, fderiv_id] at eq
  intro x y same
  have e : (fderiv ℝ (unpack param) (pack param p)) (fderiv ℝ (pack param) p x) = x :=
    congrArg (fun lin : (ℝ × Vec 3) →L[ℝ] (ℝ × Vec 3) => lin x) eq
  have f : (fderiv ℝ (unpack param) (pack param p)) (fderiv ℝ (pack param) p y) = y :=
    congrArg (fun lin : (ℝ × Vec 3) →L[ℝ] (ℝ × Vec 3) => lin y) eq
  rw [← e, ← f, same]

theorem dilation_raw_ne_zero {param : ℝ} (hp : 0 < param) {point : Vec 4} (unit : ‖point‖ = 1) :
    (!₂[point 0, point 1, point 2 / √param, point 3] : Vec 4) ≠ 0 := by
  intro zero
  have slot (i : Fin 4) := congrArg (fun vec : Vec 4 => vec i) zero
  have z0 : point 0 = 0 := slot 0
  have z1 : point 1 = 0 := slot 1
  have z2 : point 2 = 0 := ((div_eq_zero_iff.mp (show point 2 / √param = 0 from slot 2)).resolve_right (Real.sqrt_pos.mpr hp).ne')
  have z3 : point 3 = 0 := slot 3
  have eq := FoldedSlice.norm4_sq point
  rw [unit, z0, z1, z2, z3] at eq
  norm_num at eq

theorem physical_smooth {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) {beta label : ℝ} (sine : Real.sin beta ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (dilatedSection param (roundSection data rows))) (beta, label) := by
  have factor := factors_positive tube (FoldedSlice.square_mem (Real.sin beta) (Real.neg_one_le_sin _) (Real.sin_le_one _)) label
  have slots := (contDiffAt_piLp 2).mp (roundSection_smooth_of_factor data rows (fun band => (cap band).1) beta label sine factor)
  let chart := uncurry (roundSection data rows)
  let raw := fun p : ℝ × ℝ => (!₂[chart p 0, chart p 1, chart p 2 / √param, chart p 3] : Vec 4)
  have nz : raw (beta, label) ≠ 0 := dilation_raw_ne_zero hp (FoldedSectionNormalization.roundSection_unit data rows beta label factor)
  apply direction_smooth (vec := raw) _ nz
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact slots 0
  · exact slots 1
  · exact (slots 2).div_const _
  · exact slots 3

theorem dilate_as_pack {param : ℝ} (hp : 0 < param) (sectionMap : Field (Vec 4)) (beta label : ℝ)
    (unit : ‖sectionMap beta label‖ = 1) (axBound : sectionMap beta label 2 ^ 2 < 1) :
    let point := sectionMap beta label
    dilatedSection param sectionMap beta label = pack param (point 2, direction (FoldedSlice.nonaxial point)) := by
  let point := sectionMap beta label
  let raw : Vec 4 := !₂[point 0, point 1, point 2 / √param, point 3]
  let phys := dilatedSection param sectionMap beta label
  let outer := FoldedSlice.nonaxial point
  have nz : raw ≠ 0 := dilation_raw_ne_zero hp unit
  have rawPos := norm_pos_iff.mpr nz
  have physUnit : ‖phys‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nz
  have ax : phys 2 = coordinate param (point 2) := dilated_coordinate hp sectionMap beta label unit axBound
  have components : FoldedSlice.nonaxial phys = ‖raw‖⁻¹ • outer := by
    ext index
    fin_cases index <;> rfl
  have nonUnit : ‖FoldedSlice.nonaxial phys‖ ^ 2 = 1 - phys 2 ^ 2 := by
    have eq := FoldedSlice.norm4_sq phys
    rw [physUnit, one_pow] at eq
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change phys 0 ^ 2 + phys 1 ^ 2 + phys 3 ^ 2 = _
    linarith
  have scale : ‖raw‖⁻¹ * ‖outer‖ = √(1 - coordinate param (point 2) ^ 2) := by
    rw [← ax, ← nonUnit, Real.sqrt_sq (norm_nonneg _), components, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr rawPos.le)]
  have outerPos : 0 < ‖outer‖ := norm_pos_iff.mpr (nonaxial_ne_zero unit axBound)
  have coef : √(1 - coordinate param (point 2)^2) * ‖outer‖⁻¹ = ‖raw‖⁻¹ := by rw [← scale, mul_assoc, mul_inv_cancel₀ outerPos.ne', mul_one]
  apply PiLp.ext
  intro i
  change phys i = pack param (point 2, direction outer) i
  fin_cases i
  · change ‖raw‖⁻¹ * point 0 = √(1-coordinate param (point 2)^2) * (‖outer‖⁻¹ * point 0)
    rw [← mul_assoc, coef]
  · change ‖raw‖⁻¹ * point 1 = √(1-coordinate param (point 2)^2) * (‖outer‖⁻¹ * point 1)
    rw [← mul_assoc, coef]
  · exact ax
  · change ‖raw‖⁻¹ * point 3 = √(1-coordinate param (point 2)^2) * (‖outer‖⁻¹ * point 3)
    rw [← mul_assoc, coef]

def physicalFoot (param : ℝ) (data : MovingData) (rows : BandRows) (axis label : ℝ) :=
  dilatedSection param (roundSection data rows) (sourceBetaSigned data rows axis label) label

theorem foot_is_packed {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    physicalFoot param data rows axis label = pack param (axis, signedAngular data rows axis label) := by
  have axial := signedFoot_axial tube rows cap buffer bound label
  have eq := dilate_as_pack hp (roundSection data rows) (sourceBetaSigned data rows axis label) label
    (signedFoot_unit tube rows axis label) (by change signedFoot data rows axis label 2 ^ 2 < 1; rwa [axial])
  change physicalFoot param data rows axis label = pack param (signedFoot data rows axis label 2,
    direction (FoldedSlice.nonaxial (signedFoot data rows axis label))) at eq
  rw [eq, axial, ← angular_eq_direction tube rows cap buffer bound label]

end Cartan.FoldedPhysicalCenterFrame
