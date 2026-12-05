import Cartan.Lib.AngularForcingDensities
import Cartan.Lib.CylinderLevelGradientCoordinates

noncomputable section

open Set Filter Topology Cartan.Round Cartan.Axial
open scoped ContDiff

namespace Cartan.AngularCylinderInteriorCoordinates

def forward (scale : ℝ) (point : Space 7) : Space 7 :=
  let radius := axial point / ‖horizontal point‖
  appendReal (angleAt point) (if scale = 0 then Real.log radius else Real.arsinh (radius / Real.sqrt scale))

private def radiusAt (scale height : ℝ) : ℝ :=
  if scale = 0 then Real.exp height else Real.sqrt scale * Real.sinh height

private def radialVector (scale : ℝ) (coord : Space 7) : Space 7 :=
  appendReal (horizontal coord) (radiusAt scale (axial coord))

private theorem split_norm (point : Space 7) :
    ‖point‖ ^ 2 = ‖horizontal point‖ ^ 2 + axial point ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp [horizontal, axial, Real.norm_eq_abs]

theorem horizontal_pos {point : Space 7} (unit : ‖point‖ = 1) (band : axial point ∈ Ioo 0 1) :
    0 < ‖horizontal point‖ := by
  have squares := split_norm point
  rw [unit] at squares
  rcases band with ⟨pos, ltOne⟩
  nlinarith [norm_nonneg (horizontal point), mul_pos (sub_pos.mpr ltOne) (show 0 < 1 + axial point by linarith)]

theorem smooth_axial : ContDiff ℝ ∞ axial := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).contDiff

private theorem smooth_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angle : E → Space 6} {time : E → ℝ} {base : E} (ha : ContDiffAt ℝ ∞ angle base)
    (ht : ContDiffAt ℝ ∞ time base) : ContDiffAt ℝ ∞ (fun point => appendReal (angle point) (time point)) base := by
  apply contDiffAt_euclidean.mpr
  intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · simpa only [appendReal, WithLp.ofLp_toLp, Fin.snoc_last] using ht
  · simpa [appendReal] using (contDiffAt_euclidean.mp ha entry)

theorem smooth_forward {scale : ℝ} {point : Space 7} (unit : ‖point‖ = 1) (band : axial point ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (forward scale) point := by
  have hp := horizontal_pos unit band
  have horizontalSmooth : ContDiffAt ℝ ∞ horizontal point := Cylinder.horizontalMap.contDiff.contDiffAt
  have normSmooth := horizontalSmooth.norm ℝ (norm_pos_iff.mp hp)
  have ratioSmooth := smooth_axial.contDiffAt.div normSmooth hp.ne'
  apply smooth_append ((normSmooth.inv hp.ne').smul horizontalSmooth)
  by_cases zero : scale = 0
  · simpa [zero] using ratioSmooth.log (div_pos band.1 hp).ne'
  · simp only [if_neg zero]
    exact Real.contDiff_arsinh.contDiffAt.comp point (ratioSmooth.div_const (Real.sqrt scale))

private theorem radial_forward {scale : ℝ} (nonneg : 0 ≤ scale) {point : Space 7}
    (unit : ‖point‖ = 1) (band : axial point ∈ Ioo 0 1) :
    radialVector scale (forward scale point) = ‖horizontal point‖⁻¹ • point := by
  have hp := horizontal_pos unit band
  have horizontalPart (vec : Space 6) (value : ℝ) : horizontal (appendReal vec value) = vec := by
    apply PiLp.ext
    intro index
    simp [horizontal, appendReal]
  have axialPart (vec : Space 6) (value : ℝ) : axial (appendReal vec value) = value := by
    simp only [axial, appendReal, WithLp.ofLp_toLp, Fin.snoc_last]
  unfold radialVector forward
  rw [horizontalPart, axialPart]
  have recovered (ratio : ℝ) (positive : 0 < ratio) : radiusAt scale
      (if scale = 0 then Real.log ratio else Real.arsinh (ratio / Real.sqrt scale)) = ratio := by
    by_cases zero : scale = 0
    · simp [radiusAt, zero, Real.exp_log positive]
    · simp only [radiusAt, if_neg zero, Real.sinh_arsinh]
      field_simp [(Real.sqrt_pos.mpr (lt_of_le_of_ne nonneg (Ne.symm zero))).ne']
  rw [recovered _ (div_pos band.1 hp)]
  apply PiLp.ext
  intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · change axial (appendReal _ _) = _
    rw [axialPart]
    simp [axial, div_eq_inv_mul]
  · simp [appendReal, angleAt, horizontal]

theorem injective_cylinder_derivative {scale : ℝ} (nonneg : 0 ≤ scale)
    {chart : Space 5 → Space 7} {base : Space 5} (smooth : ContDiffAt ℝ ∞ chart base)
    (injective : Function.Injective (fderiv ℝ chart base))
    (unit : ∀ᶠ coord in 𝓝 base, ‖chart coord‖ = 1) (band : axial (chart base) ∈ Ioo 0 1) :
    Function.Injective (fderiv ℝ (forward scale ∘ chart) base) := by
  let point := chart base
  have unitBase := unit.self_of_nhds
  have bandNear : ∀ᶠ coord in 𝓝 base, axial (chart coord) ∈ Ioo 0 1 :=
    (smooth_axial.continuous.continuousAt.comp smooth.continuousAt) (isOpen_Ioo.mem_nhds band)
  let back := NormedSpace.normalize ∘ radialVector scale
  have inverse : back ∘ (forward scale ∘ chart) =ᶠ[𝓝 base] chart := by
    filter_upwards [unit, bandNear] with coord unitCoord coordBand
    change NormedSpace.normalize (radialVector scale (forward scale (chart coord))) = chart coord
    rw [radial_forward nonneg unitCoord coordBand, NormedSpace.normalize_smul_of_pos
      (inv_pos.mpr (horizontal_pos unitCoord coordBand)), NormedSpace.normalize_eq_self_of_norm_eq_one unitCoord]
  have smoothRadial : ContDiffAt ℝ ∞ (radialVector scale) (forward scale point) := by
    apply smooth_append (show ContDiffAt ℝ ∞ horizontal _ from Cylinder.horizontalMap.contDiff.contDiffAt)
    by_cases zero : scale = 0
    · simp only [radiusAt, if_pos zero]
      exact Real.contDiff_exp.contDiffAt.comp (forward scale point) smooth_axial.contDiffAt
    · simp only [radiusAt, if_neg zero]
      exact (contDiffAt_const (c := Real.sqrt scale)).mul
        (Real.contDiff_sinh.contDiffAt.comp (forward scale point) smooth_axial.contDiffAt)
  have nonzero : radialVector scale (forward scale point) ≠ 0 := by
    rw [radial_forward nonneg unitBase band]
    exact smul_ne_zero (inv_ne_zero (horizontal_pos unitBase band).ne') (norm_pos_iff.mp (by rw [show ‖point‖ = 1 from unitBase]; norm_num))
  have smoothBack : ContDiffAt ℝ ∞ back (forward scale point) :=
    ((smoothRadial.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul smoothRadial
  have smoothCylinder := (smooth_forward (scale := scale) unitBase band).comp base smooth
  have equality := inverse.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp base (smoothBack.differentiableAt (by decide)) (smoothCylinder.differentiableAt (by decide))] at equality
  intro left right equal
  apply injective
  rw [← equality]
  exact congrArg (fderiv ℝ back (forward scale point)) equal

end Cartan.AngularCylinderInteriorCoordinates
