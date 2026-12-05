import Cartan.Lib.FoldedBindingBaseRegularity
import Cartan.Lib.FoldedMeridianSampling
import Cartan.Lib.SmoothIntegralWallDivision

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedBindingSignedSource

open Folded FoldedSlice FoldedBindingBaseRegularity MovingFoldedFrameSmooth

def equator (label : ℝ) : Vec 3 := !₂[Real.cos label,Real.sin label,0]

theorem equator_norm (label : ℝ) : ‖equator label‖ = 1 := by
  simp [equator, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq]

def angleCoefficient (data : MovingData) (rows : BandRows) (pair : ℝ × ℝ) : ℝ :=
  let radial := Real.sin pair.1 ^ 2
  let sine := Real.sin (3*pair.2)
  (√(stretch secondScale radial))⁻¹ ^ 3 * ∑ band : Fin 12,
    native secondScale radial ^ (3*band.val) * radialRowAt firstScale (data.seed.rows band) radial *
      cheb (2*band.val+1) sine +
    (√(stretch splineScale radial))⁻¹ ^ 3 * ∑ band : Fin 96,
      legendre (2*band.val+1) sine * rows band (native splineScale radial)

theorem angleCoefficient_regular (data : MovingData) (rows : BandRows)
    (smooth : ∀ band, ContDiff ℝ ∞ (rows band)) (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (angleCoefficient data rows) p := by
  let radial := fun q : ℝ × ℝ => Real.sin q.1 ^ 2
  have nonneg : 0 ≤ radial p := sq_nonneg _
  have hr : ContDiffAt ℝ ∞ radial p := by dsimp [radial]; fun_prop
  have hn := (stretch_second nonneg).ne'
  have hv := (stretch_spline nonneg).ne'
  have hs := (Real.sqrt_pos.mpr (stretch_second nonneg)).ne'
  have hw := (Real.sqrt_pos.mpr (stretch_spline nonneg)).ne'
  have str (scale : ℝ) : ContDiffAt ℝ ∞ (fun q => stretch scale (radial q)) p := by unfold stretch; fun_prop
  have row (band : Fin 96) : ContDiffAt ℝ ∞ (fun q => rows band (native splineScale (radial q))) p :=
    (smooth band).contDiffAt.comp p (native_at hr hv)
  change ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ => (√(stretch secondScale (radial pair)))⁻¹ ^ 3 *
    (∑ band : Fin 12, native secondScale (radial pair) ^ (3*band.val) *
      radialRowAt firstScale (data.seed.rows band) (radial pair) * cheb (2*band.val+1) (Real.sin (3*pair.2))) +
    (√(stretch splineScale (radial pair)))⁻¹ ^ 3 * ∑ band : Fin 96,
      legendre (2*band.val+1) (Real.sin (3*pair.2)) * rows band (native splineScale (radial pair))) p
  fun_prop (disch := assumption)

private theorem angle_eq (data : MovingData) (rows : BandRows) (beta label : ℝ) (ht : 0 ≤ Real.sin beta) :
    let radial := Real.sin beta ^ 2
    let sine := Real.sin (3*label)
    seedAngle firstScale secondScale data.seed radial sine + (√(native splineScale radial))^3 *
      (∑ band : Fin 96, legendre (2*band.val+1) sine * rows band (native splineScale radial)) =
      Real.sin beta ^ 3 * angleCoefficient data rows (beta,label) := by
  dsimp only [seedAngle, angleCoefficient]
  have root (scale : ℝ) : √(native scale (Real.sin beta^2)) = Real.sin beta * (√(stretch scale (Real.sin beta^2)))⁻¹ := by
    rw [native, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht, div_eq_mul_inv]
  simp only [root, mul_pow]
  ring

private def rayQuot (base : FoldedBase) (p : ℝ × ℝ) : Vec 4 :=
  !₂[1,0,0,Real.sin p.1 ^ 2 * Real.sin (3*p.2) * heightAt base (Real.sin p.1^2)]

private def factoredRay (base : FoldedBase) (p : ℝ × ℝ) :=
  ‖baseRay base p.1 p.2‖⁻¹ • nonaxial (rotateSection (rotAngle base p.1 p.2) (rayQuot base p))

private theorem nonaxial_regular {field : ℝ × ℝ → Vec 4} {p : ℝ × ℝ} (regular : ContDiffAt ℝ ∞ field p) :
    ContDiffAt ℝ ∞ (fun arg => nonaxial (field arg)) p := by
  apply (contDiffAt_piLp 2).mpr
  intro slot
  fin_cases slot
  · exact (contDiffAt_piLp 2).mp regular 0
  · exact (contDiffAt_piLp 2).mp regular 1
  · exact (contDiffAt_piLp 2).mp regular 3

private theorem factoredRay_regular (base : FoldedBase) (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (factoredRay base) p := by
  obtain ⟨ray,_,angle⟩ := base_fields base p
  have hv : ContDiffAt ℝ ∞ (rayQuot base) p := by
    unfold rayQuot; apply vec4 <;> try exact contDiffAt_const
    have row : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => heightAt base (Real.sin q.1^2)) p :=
      row_at _ (by fun_prop) (sq_nonneg _)
    fun_prop
  exact ((ray.norm ℝ (baseRay_ne_zero base p.1 p.2)).inv (norm_ne_zero_iff.mpr (baseRay_ne_zero base p.1 p.2))).smul
    (nonaxial_regular (rotate_smooth angle hv))

private theorem ray_agrees (base : FoldedBase) (beta label : ℝ) :
    nonaxial (foldedFrame firstScale secondScale base beta label).1 =
      Real.sin beta • factoredRay base (beta,label) := by
  rw [frame_eq]
  ext slot
  fin_cases slot <;> simp [factoredRay, nonaxial, rotateSection, direction, rayQuot, baseRay, rayVec] <;> ring

private theorem normal_regular (base : FoldedBase) {p : ℝ × ℝ} (nonzero : baseNormal base p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => nonaxial (foldedFrame firstScale secondScale base q.1 q.2).2) p := by
  obtain ⟨_,reg,angle⟩ := base_fields base p
  exact nonaxial_regular (rotate_smooth angle (((reg.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul reg))

theorem round_unit (data : MovingData) (rows : BandRows) {beta label : ℝ}
    (hn : baseNormal data.base beta label ≠ 0) : ‖roundSection data rows beta label‖ = 1 := by
  have unit (angle : ℝ) : ‖Real.cos angle • (foldedFrame firstScale secondScale data.base beta label).1 +
      Real.sin angle • (foldedFrame firstScale secondScale data.base beta label).2‖ ^ 2 = 1 := by
    rw [frame_eq, norm_add_sq_real]
    simp [rotate_norm, rotate_inner, direction, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, base_inner, hn, baseRay_ne_zero, sq_abs, add_comm]
  have h : ‖roundSection data rows beta label‖ ^ 2 = 1 := unit _
  nlinarith [norm_nonneg (roundSection data rows beta label)]

theorem exists_signed_factor (data : MovingData) (rows : BandRows) (smooth : ∀ band, ContDiff ℝ ∞ (rows band)) :
    ∃ field : ℝ × ℝ → Vec 3, (∀ z, field (0,z) = equator z) ∧
      (∀ z, ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ field p ∧ ‖roundSection data rows p.1 p.2‖ = 1) ∧
      ∀ beta label, 0 ≤ Real.sin beta → nonaxial (roundSection data rows beta label) =
        Real.sin beta • field (beta,label) := by
  obtain ⟨mult, multReg, multEq⟩ := Polar.smooth_divide_linear_wall (ContinuousLinearMap.id ℝ ℝ) 1
    rfl Real.contDiff_sin (fun x hx => by change x = 0 at hx; simp [hx])
  let coeff := angleCoefficient data rows
  let angle := fun p : ℝ × ℝ => Real.sin p.1 ^ 3 * coeff p
  let weight := fun p : ℝ × ℝ => Real.sin p.1^2 * coeff p * mult (angle p)
  let normal := fun p : ℝ × ℝ => nonaxial (foldedFrame firstScale secondScale data.base p.1 p.2).2
  let field := fun p : ℝ × ℝ => Real.cos (angle p) • factoredRay data.base p + weight p • normal p
  refine ⟨field, ?_, ?_, ?_⟩
  · intro z
    have normRay : ‖baseRay data.base 0 z‖ = 1 := by
      simp [baseRay, rayVec, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp [field, angle, weight, factoredRay, normRay, rayQuot, rotAngle, rotateSection, nonaxial,
      turning_zero, equator]
  · intro z
    have hn := (base_fields data.base (0,z)).2.1.continuousAt.eventually_ne (normal_zero_ne data.base z)
    filter_upwards [hn] with p hp
    have ca : ContDiffAt ℝ ∞ coeff p := angleCoefficient_regular data rows smooth p
    have regular : ContDiffAt ℝ ∞ angle p := by dsimp [angle]; fun_prop
    have wm : ContDiffAt ℝ ∞ (fun q => mult (angle q)) p := multReg.contDiffAt.comp p regular
    have wr : ContDiffAt ℝ ∞ weight p := by dsimp [weight]; fun_prop
    exact ⟨(regular.cos.smul (factoredRay_regular data.base p)).add (wr.smul (normal_regular data.base hp)),
      round_unit data rows hp⟩
  · intro beta label ht
    have hw : Real.sin (angle (beta,label)) = Real.sin beta * weight (beta,label) := by
      rw [multEq]; change (Real.sin beta^3 * coeff _) * _ = _
      dsimp only [weight]; ring
    unfold roundSection
    dsimp only
    rw [angle_eq data rows beta label ht]
    change nonaxial (Real.cos (angle (beta,label)) • _ + Real.sin (angle (beta,label)) • _) = _
    have split (a b : ℝ) (v w : Vec 4) : nonaxial (a • v + b • w) = a • nonaxial v + b • nonaxial w := by
      ext i; fin_cases i <;> rfl
    rw [split, ray_agrees, hw]
    simp only [field, smul_add, smul_smul, normal, mul_comm (Real.cos _) (Real.sin beta)]

end Cartan.FoldedBindingSignedSource
