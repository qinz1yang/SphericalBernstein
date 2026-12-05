import Cartan.Lib.MovingSplineKnots
import Cartan.Lib.SpatialHolomorphicDerivatives

noncomputable section

open Set
open scoped ContDiff
namespace Cartan.MovingRayControls

private theorem polynomial_smooth (poly : Polynomial ℝ) (order : ℕ∞ω) (point : ℝ) :
    ContDiffAt ℝ order (fun val => poly.eval val) point := by
  simp only [Polynomial.eval_eq_sum_range]
  fun_prop

private theorem ofReal_smooth (order : ℕ∞ω) (point : ℝ) : ContDiffAt ℝ order Complex.ofReal point :=
  Complex.ofRealCLM.contDiff.contDiffAt

attribute [local fun_prop] polynomial_smooth ofReal_smooth

theorem scales_pos : 0 < firstScale ∧ 0 < secondScale ∧ 0 < splineScale := by
  norm_num [firstScale, secondScale, splineScale]

theorem stretch_pos {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Ioo 0 1) :
    0 < stretch scale radial := by
  unfold stretch
  nlinarith [mul_pos hs (sub_pos.mpr hr.2), hr.1]

theorem native_mem {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Ioo 0 1) :
    native scale radial ∈ Ioo 0 1 := by
  refine ⟨div_pos hr.1 (stretch_pos hs hr), (div_lt_one (stretch_pos hs hr)).2 ?_⟩
  unfold stretch
  nlinarith [mul_pos hs (sub_pos.mpr hr.2)]

theorem native_smooth {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (native scale) radial := by
  exact contDiffAt_id.div (by unfold stretch; fun_prop) (stretch_pos hs hr).ne'

theorem row_smooth {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Ioo 0 1) (row : List ℚ) :
    ContDiffAt ℝ ∞ (radialRowAt scale row) radial := by
  have := native_smooth hs hr
  unfold radialRowAt cheb
  fun_prop

theorem turn_smooth (base : FoldedBase) {point : ℝ × ℝ} (hr : point.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => turnField firstScale secondScale base arg.1 arg.2) point := by
  have hn := (native_smooth scales_pos.2.1 hr).comp point contDiffAt_fst
  have hrow (band : Fin 16) := (row_smooth scales_pos.1 hr (base.turn band)).comp point contDiffAt_fst
  unfold turnField cheb
  fun_prop

theorem seed_smooth (seed : Seed) {point : ℝ × ℝ} (hr : point.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => seedAngle firstScale secondScale seed arg.1 arg.2) point := by
  have hn := (native_smooth scales_pos.2.1 hr).comp point contDiffAt_fst
  have hp := (native_mem scales_pos.2.1 hr).1.ne'
  have hrow (band : Fin 12) := (row_smooth scales_pos.1 hr (seed.rows band)).comp point contDiffAt_fst
  unfold seedAngle cheb
  fun_prop (disch := assumption)

theorem fit_entire (profile : Profile) (band : Fin 96) (index : Fin 525) :
    Differentiable ℂ (fitControl profile band index) := by
  unfold fitControl
  split <;> fun_prop

theorem angle_entire (seed : Seed) (profile : Profile) (radial sine : ℝ) :
    Differentiable ℂ (fun param => normalAngle seed profile param radial sine) := by
  have := fit_entire profile
  unfold normalAngle
  fun_prop

theorem rawRay_entire (data : MovingData) (beta label : ℝ) :
    Differentiable ℂ (fun param => rawRay data.base data.seed data.profile param beta label) := by
  have := angle_entire data.seed data.profile (Real.sin beta ^ 2) (Real.sin (3 * label))
  unfold rawRay
  fun_prop

theorem angle_smooth (seed : Seed) (profile : Profile) {point : ℂ × ℝ × ℝ} (inside : point.2.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ 12 (fun arg : ℂ × ℝ × ℝ => normalAngle seed profile arg.1 arg.2.1 arg.2.2) point := by
  have hs := ((seed_smooth seed inside).of_le (m := 12) (by simp)).comp point contDiffAt_snd
  have radialReg : ContDiffAt ℝ 12 (fun arg : ℂ × ℝ × ℝ => native splineScale arg.2.1) point :=
    ((native_smooth scales_pos.2.2 inside).of_le (by simp)).comp point (contDiffAt_fst.comp point contDiffAt_snd)
  have hn := native_mem scales_pos.2.2 inside
  have hsqrt := radialReg.sqrt hn.1.ne'
  have splineReg (index : Fin 525) := (MovingSplineKnots.basisSpline_contDiffAt (spans := 512) (by decide) hn index).comp point radialReg
  have fitReg (band : Fin 96) (index : Fin 525) : ContDiffAt ℝ 12 (fun arg : ℂ × ℝ × ℝ => fitControl profile band index arg.1) point :=
    (((fit_entire profile band index).contDiff (n := 12)).restrict_scalars ℝ).contDiffAt.comp point contDiffAt_fst
  simp only [normalAngle, legendre, Polynomial.eval₂_eq_eval_map]
  fun_prop (disch := assumption)

end Cartan.MovingRayControls
