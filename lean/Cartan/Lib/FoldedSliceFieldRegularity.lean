import Cartan.Lib.FoldedSliceFrame
import Cartan.Lib.FoldedSplineKnotRegularity

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedSlice

theorem native_interior {scale radial : ℝ} (hs : 0 < scale) (hr : radial ∈ Ioo (0 : ℝ) 1) :
    0 < stretch scale radial ∧ native scale radial ∈ Ioo (0 : ℝ) 1 := by
  have lt : radial < stretch scale radial := by unfold stretch; nlinarith [mul_pos hs (sub_pos.mpr hr.2)]
  have pos := hr.1.trans lt
  exact ⟨pos, div_pos hr.1 pos, (div_lt_one pos).mpr lt⟩

theorem square_mem (sine : ℝ) (lo : -1 ≤ sine) (hi : sine ≤ 1) : sine ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + sine) (by linarith : 0 ≤ 1 - sine)]⟩

section Fields

variable {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom] {site : Dom}
  {rad ang : Dom → ℝ} {order : WithTop ℕ∞}

@[fun_prop] theorem cheb_regular (degree : ℕ) (ha : ContDiffAt ℝ order ang site) :
    ContDiffAt ℝ order (fun arg => cheb degree (ang arg)) site := by
  have h : ContDiff ℝ order (cheb degree) := by
    unfold cheb
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
      (Polynomial.Chebyshev.T ℝ degree).contDiff_aeval (𝕜 := ℝ) order
  exact h.contDiffAt.comp site ha

@[fun_prop] theorem legendre_regular (degree : ℕ) (ha : ContDiffAt ℝ order ang site) :
    ContDiffAt ℝ order (fun arg => legendre degree (ang arg)) site :=
  ((Polynomial.shiftedLegendre degree).contDiff_aeval (𝕜 := ℝ) order).contDiffAt.comp site
    (show ContDiffAt ℝ order (fun arg => (1 - ang arg) / 2) site by fun_prop)

@[fun_prop] theorem native_regular (scale : ℝ) (hs : 0 < scale) (hr : ContDiffAt ℝ order rad site)
    (hm : rad site ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ order (fun arg => native scale (rad arg)) site := by
  exact hr.div (contDiffAt_const.add (contDiffAt_const.mul hr)) (native_interior hs hm).1.ne'

@[fun_prop] theorem row_regular (scale : ℝ) (coeff : List ℚ) (hs : 0 < scale)
    (hr : ContDiffAt ℝ order rad site) (hm : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ order (fun arg => radialRowAt scale coeff (rad arg)) site := by
  unfold radialRowAt
  fun_prop (disch := assumption)

@[fun_prop] theorem height_regular (base : FoldedBase) (hr : ContDiffAt ℝ order rad site)
    (hm : rad site ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ order (fun arg => heightAt base (rad arg)) site :=
  row_regular _ _ (by norm_num [firstScale]) hr hm

@[fun_prop] theorem turning_regular (base : FoldedBase) (hr : ContDiffAt ℝ order rad site)
    (ha : ContDiffAt ℝ order ang site) (hm : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ order (fun arg => turning base (rad arg) (ang arg)) site := by
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hs : 0 < secondScale := by norm_num [secondScale]
  unfold turning turnField
  fun_prop (disch := assumption)

@[fun_prop] private theorem cast_regular (hr : ContDiffAt ℝ order rad site) :
    ContDiffAt ℝ order (fun arg => (rad arg : ℂ)) site :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp site hr

@[fun_prop] theorem angle_regular (seed : Seed) (profile : Profile) (param : ℂ)
    (hr : ContDiffAt ℝ 2 rad site) (ha : ContDiffAt ℝ 2 ang site) (hm : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => normalAngle seed profile param (rad arg) (ang arg)) site := by
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hs : 0 < secondScale := by norm_num [secondScale]
  have hz : 0 < splineScale := by norm_num [splineScale]
  have pos := (native_interior hs hm).2.1.ne'
  have sPos := (native_interior hz hm).2.1.ne'
  have spl (index : Fin 525) : ContDiffAt ℝ 2
      (fun arg => basisSpline (spans := 512) index (native splineScale (rad arg))) site := by
    have hb : ContDiffAt ℝ 2 (basisSpline (spans := 512) index) (native splineScale (rad site)) :=
      FoldedSpline.basisSpline_contDiffAt (spans := 512) (by decide) index (native_interior hz hm).2
    exact hb.comp site (native_regular _ hz hr hm)
  dsimp only [normalAngle, seedAngle]
  fun_prop (disch := assumption)

@[fun_prop] theorem gain_regular (base : FoldedBase) (hr : ContDiffAt ℝ order rad site)
    (ha : ContDiffAt ℝ order ang site) (hm : rad site ∈ Ioo (0 : ℝ) 1) (hs : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ order (fun arg => gain base (rad arg) (ang arg)) site := by
  have hp := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (turning base (rad site) (ang site)))
  unfold gain
  fun_prop (disch := first | assumption | linarith)

private theorem partial_angular (base : FoldedBase) {point : ℝ × ℝ} (hm : point.1 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun pair : ℝ × ℝ => deriv (turning base pair.1) pair.2) point := by
  have h : ContDiffAt ℝ (2+1) (Function.uncurry (fun pair : ℝ × ℝ => turning base pair.1)) (point, point.2) := by
    change ContDiffAt ℝ _ (fun arg : (ℝ × ℝ) × ℝ => turning base arg.1.1 arg.2) _
    exact turning_regular base (by fun_prop) (by fun_prop) hm
  simpa only [fderiv_apply_one_eq_deriv] using
    (h.fderiv_succ (g := Prod.snd) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private theorem partial_radial (base : FoldedBase) {point : ℝ × ℝ} (hm : point.1 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun pair : ℝ × ℝ => deriv (fun arg => turning base arg pair.2) pair.1) point := by
  have h : ContDiffAt ℝ (2+1) (Function.uncurry (fun (pair : ℝ × ℝ) arg => turning base arg pair.2)) (point, point.1) := by
    change ContDiffAt ℝ _ (fun arg : (ℝ × ℝ) × ℝ => turning base arg.2 arg.1.2) _
    exact turning_regular base (by fun_prop) (by fun_prop) hm
  simpa only [fderiv_apply_one_eq_deriv] using
    (h.fderiv_succ (g := Prod.fst) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))

@[fun_prop] theorem tangent_regular (base : FoldedBase) (hr : ContDiffAt ℝ 2 rad site)
    (ha : ContDiffAt ℝ 2 ang site) (hm : rad site ∈ Ioo (0 : ℝ) 1) (hs : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => tangentAt base (rad arg) (ang arg)) site := by
  have hd := (partial_angular base (point := (rad site, ang site)) hm).comp site (hr.prodMk ha)
  change ContDiffAt ℝ 2 (fun arg => deriv (turning base (rad arg)) (ang arg)) site at hd
  unfold tangentAt
  fun_prop (disch := assumption)

@[fun_prop] theorem slope_regular (base : FoldedBase) (hr : ContDiffAt ℝ 2 rad site)
    (ha : ContDiffAt ℝ 2 ang site) (hm : rad site ∈ Ioo (0 : ℝ) 1) (hs : ang site ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (fun arg => slopeAt base (rad arg) (ang arg)) site := by
  have hd := (partial_radial base (point := (rad site, ang site)) hm).comp site (hr.prodMk ha)
  change ContDiffAt ℝ 2 (fun arg => deriv (fun value => turning base value (ang arg)) (rad arg)) site at hd
  have hh : ContDiffAt ℝ (2+1) (heightAt base) (rad site) := height_regular base contDiffAt_id hm
  have hder : ContDiffAt ℝ 2 (deriv (heightAt base)) (rad site) := by
    simpa only [fderiv_apply_one_eq_deriv] using hh.fderiv_right_succ.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have hh' : ContDiffAt ℝ 2 (fun arg => deriv (heightAt base) (rad arg)) site := hder.comp site hr
  unfold slopeAt
  fun_prop (disch := assumption)

end Fields

end Cartan.FoldedSlice
