import Cartan.Lib.AngularSlopeBochner
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.AngularCylinderAdaptedTrace

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Filter

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point : Point size}

theorem pair_comm (left right : Point size) : pairing left right = pairing right left := by
  simp [pairing, mul_comm, real_inner_comm]

@[simp] theorem pair_add_left (left middle right : Point size) :
    pairing (left + middle) right = pairing left right + pairing middle right :=
  (pairingForm (size := size)).map_add₂ left middle right

@[simp] theorem pair_add_right (left middle right : Point size) :
    pairing left (middle + right) = pairing left middle + pairing left right :=
  (pairingForm left).map_add middle right

@[simp] theorem pair_sub_left (left middle right : Point size) :
    pairing (left - middle) right = pairing left right - pairing middle right :=
  congrArg (fun map : Point size →ₗ[ℝ] ℝ => map right) (pairingForm.map_sub left middle)

@[simp] theorem pair_sub_right (left middle right : Point size) :
    pairing left (middle - right) = pairing left middle - pairing left right :=
  (pairingForm left).map_sub middle right

@[simp] theorem pair_smul_left (scalar : ℝ) (left right : Point size) :
    pairing (scalar • left) right = scalar * pairing left right :=
  congrArg (fun map : Point size →ₗ[ℝ] ℝ => map right) (pairingForm.map_smul scalar left)

@[simp] theorem pair_smul_right (scalar : ℝ) (left right : Point size) :
    pairing left (scalar • right) = scalar * pairing left right :=
  (pairingForm left).map_smul scalar right

@[simp] theorem pair_zero_left (right : Point size) : pairing 0 right = 0 := by simp [pairing]
@[simp] theorem pair_zero_right (left : Point size) : pairing left 0 = 0 := by simp [pairing]

theorem pair_lp (left right : Point size) :
    pairing left right = inner ℝ (WithLp.toLp 2 left) (WithLp.toLp 2 right) := by
  rw [WithLp.prod_inner_apply]
  simp [pairing, RCLike.inner_apply, mul_comm]

theorem length_lp (vec : Point size) : length vec = ‖WithLp.toLp 2 vec‖ := by
  rw [length, pair_lp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem length_nonneg (vec : Point size) : 0 ≤ length vec := by rw [length_lp]; positivity

theorem length_sq (vec : Point size) : length vec ^ 2 = pairing vec vec := by
  rw [length_lp, pair_lp, real_inner_self_eq_norm_sq]

theorem length_eq_zero (vec : Point size) : length vec = 0 ↔ vec = 0 := by
  rw [length_lp, norm_eq_zero]; exact (WithLp.toLp_injective 2).eq_iff

@[simp] theorem length_smul (scalar : ℝ) (vec : Point size) :
    length (scalar • vec) = |scalar| * length vec := by
  simp [length_lp, norm_smul]

theorem length_add_le (left right : Point size) : length (left + right) ≤ length left + length right := by
  simpa only [length_lp, WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 left) (WithLp.toLp 2 right)

theorem abs_pair_le (left right : Point size) : |pairing left right| ≤ length left * length right := by
  simpa only [pair_lp, length_lp] using abs_real_inner_le_norm (WithLp.toLp 2 left) (WithLp.toLp 2 right)

theorem tangent_apply_fixed (vec : Point size) (hv : inner ℝ point.2 vec.2 = 0) :
    tangent point vec = vec := tangentLinear_fixed point vec hv

theorem tangent_radial (hu : inner ℝ point.2 point.2 = 1) (vec : Point size) :
    inner ℝ point.2 (tangent point vec).2 = 0 := by
  simp only [tangent, inner_sub_right, real_inner_smul_right, hu, mul_one, sub_self]

theorem tangent_pair (vec test : Point size) (ht : inner ℝ point.2 test.2 = 0) :
    pairing (tangent point vec) test = pairing vec test := by
  simp [pairing, tangent, inner_sub_left, real_inner_smul_left, ht]

def perp (normal vec : Point size) : Point size := vec - pairing vec normal • normal

theorem pair_perp (normal vec : Point size) (hn : pairing normal normal = 1) :
    pairing (perp normal vec) normal = 0 := by simp [perp, hn]

theorem perp_length_le (normal vec : Point size) (hn : pairing normal normal = 1) :
    length (perp normal vec) ≤ length vec := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (length_nonneg _)
  rw [length_sq, length_sq]
  simp only [perp, pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right]
  rw [pair_comm normal vec, hn]
  nlinarith [sq_nonneg (pairing vec normal)]

theorem perp_gap_length (normal other vec : Point size) (hn : pairing normal normal = 1)
    (ho : pairing other other = 1) :
    length (perp normal vec - perp other vec) ^ 2 ≤
      2 * (1 - pairing normal other ^ 2) * length vec ^ 2 := by
  let sum := other + normal
  let diff := other - normal
  have hs : pairing sum diff = 0 := by simp [sum, diff, hn, ho, pair_comm normal other]; ring
  have hsum : length sum ^ 2 = 2 + 2 * pairing normal other := by
    simp [sum, length_sq, hn, ho, pair_comm other normal]; ring
  have hdiff : length diff ^ 2 = 2 - 2 * pairing normal other := by
    simp [diff, length_sq, hn, ho, pair_comm other normal]; ring
  have he : perp normal vec - perp other vec =
      (1 / 2 : ℝ) • (pairing vec sum • diff + pairing vec diff • sum) := by
    simp only [perp, sum, diff, pair_add_right, pair_sub_right]
    match_scalars <;> ring
  have habs (arg : Point size) : pairing vec arg ^ 2 ≤ length vec ^ 2 * length arg ^ 2 := by
    have hb := abs_pair_le vec arg
    have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
    simpa only [sq_abs, mul_pow] using hh
  have hl := mul_le_mul_of_nonneg_right (habs sum) (sq_nonneg (length diff))
  have hr := mul_le_mul_of_nonneg_right (habs diff) (sq_nonneg (length sum))
  have hcalc : length (perp normal vec - perp other vec) ^ 2 =
      (pairing vec sum ^ 2 * length diff ^ 2 + pairing vec diff ^ 2 * length sum ^ 2) / 4 := by
    rw [he, length_sq]
    simp only [pair_smul_left, pair_smul_right, pair_add_left, pair_add_right, hs,
      show pairing diff sum = 0 by rwa [pair_comm], mul_zero, add_zero, zero_add,
      length_sq]
    ring
  rw [hcalc, hsum, hdiff] at ⊢
  rw [hsum, hdiff] at hl hr
  nlinarith only [hl, hr]

theorem grad_pair_tangent (field : Point size → ℝ) (hf : DifferentiableAt ℝ field point)
    (vec : Point size) : pairing (grad field point) vec = fderiv ℝ field point (tangent point vec) := by
  have hs := hf.hasFDerivAt.comp (f := fun pos : Vector size => (point.1, pos)) point.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 point.2)
  have hg (arg : Vector size) : inner ℝ (gradient (fun pos => field (point.1, pos)) point.2) arg =
      fderiv ℝ field point (0, arg) := by
    rw [inner_gradient_left]
    exact DFunLike.congr_fun hs.fderiv _
  have hv : tangent point vec = vec.1 • ((1, 0) : Point size) + (0, (tangent point vec).2) := by
    ext <;> simp [tangent]
  rw [hv, map_add, map_smul]
  simp only [pairing, grad, tangent, inner_sub_left, real_inner_smul_left, smul_eq_mul]
  rw [← hg, inner_sub_right, real_inner_smul_right,
    real_inner_comm point.2 (gradient (fun pos => field (point.1, pos)) point.2)]
  ring

theorem line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {field : Point size → F} (hf : DifferentiableAt ℝ field point) (dir : Point size) :
    HasDerivAt (fun time : ℝ => field (point + time • dir)) (fderiv ℝ field point dir) 0 := by
  have hl : HasDerivAt (fun time : ℝ => point + time • dir) dir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add point
  have hh : HasFDerivAt field (fderiv ℝ field point) (point + (0 : ℝ) • dir) := by
    simpa using hf.hasFDerivAt
  exact hh.comp_hasDerivAt 0 hl

theorem deriv_pair {left right : ℝ → Point size} {left' right' : Point size}
    (hl : HasDerivAt left left' 0) (hr : HasDerivAt right right' 0) :
    HasDerivAt (fun time => pairing (left time) (right time))
      (pairing left' (right 0) + pairing (left 0) right') 0 := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := left 0)).comp_hasDerivAt 0 hl
  have h₂ := (hasFDerivAt_fst (𝕜 := ℝ) (p := right 0)).comp_hasDerivAt 0 hr
  have h₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := left 0)).comp_hasDerivAt 0 hl
  have h₄ := (hasFDerivAt_snd (𝕜 := ℝ) (p := right 0)).comp_hasDerivAt 0 hr
  convert (h₁.mul h₂).add (h₃.inner (𝕜 := ℝ) h₄) using 1
  · funext time; simp [pairing]
  · simp [pairing]; ring

theorem length_smooth {field : Point size → Point size} (hf : ContDiffAt ℝ ∞ field point)
    (hn : field point ≠ 0) : ContDiffAt ℝ ∞ (fun pos => length (field pos)) point := by
  have h₁ := hf.fst.mul hf.fst
  have h₂ := hf.snd.inner ℝ hf.snd
  apply (h₁.add h₂).sqrt
  change pairing (field point) (field point) ≠ 0
  rw [← length_sq, pow_ne_zero_iff (by decide)]
  exact mt (length_eq_zero _).mp hn

theorem normal_smooth {field : Point size → ℝ} (hf : ContDiffAt ℝ ∞ field point)
    (hn : grad field point ≠ 0) : ContDiffAt ℝ ∞ (unitNormal field) point :=
  ((length_smooth (gradSmoothAt hf) hn).inv (mt (length_eq_zero _).mp hn)).smul (gradSmoothAt hf)

theorem normal_pair_self {field : Point size → ℝ} (hn : grad field point ≠ 0) :
    pairing (unitNormal field point) (unitNormal field point) = 1 := by
  have hl := mt (length_eq_zero (grad field point)).mp hn
  rw [unitNormal, pair_smul_left, pair_smul_right, ← length_sq]
  field_simp

theorem normal_radial (field : Point size → ℝ) (hu : inner ℝ point.2 point.2 = 1) :
    inner ℝ point.2 (unitNormal field point).2 = 0 := by
  rw [unitNormal, Prod.smul_snd, real_inner_smul_right,
    real_inner_comm (grad field point).2 point.2, grad_radial_inner hu,
    mul_zero]

theorem hessian_vec_symm {field : Point size → ℝ} (hf : ContDiffAt ℝ ∞ field point)
    (left right : Point size) (hl : inner ℝ point.2 left.2 = 0)
    (hr : inner ℝ point.2 right.2 = 0) :
    pairing (fderiv ℝ (grad field) point left) right =
      pairing (fderiv ℝ (grad field) point right) left := by
  let line (dir : Point size) (time : ℝ) := point + time • dir
  have ht (dir test : Point size) (htest : inner ℝ point.2 test.2 = 0) :
      HasDerivAt (fun time : ℝ => tangent (line dir time) test)
        (-(inner ℝ dir.2 test.2) • (0, point.2)) 0 := by
    have he (time : ℝ) : tangent (line dir time) test =
        test - (time * inner ℝ dir.2 test.2) • ((0, point.2) + time • (0, dir.2) : Point size) := by
      apply Prod.ext
      · simp [tangent]
      · simp [tangent, line, inner_add_left, real_inner_smul_left, htest]
    simp_rw [he]
    convert ((((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ dir.2 test.2)).smul
      (((hasDerivAt_id (0 : ℝ)).smul_const ((0, dir.2) : Point size)).const_add (0, point.2))).const_sub test) using 1
    · rfl
    · simp [neg_smul]
  have hformula (dir test : Point size) (htest : inner ℝ point.2 test.2 = 0) :
      pairing (fderiv ℝ (grad field) point dir) test =
        fderiv ℝ (fderiv ℝ field) point dir test -
          inner ℝ dir.2 test.2 * fderiv ℝ field point (0, point.2) := by
    have hg := deriv_pair (line_deriv ((gradSmoothAt hf).differentiableAt (by simp)) dir)
      (hasDerivAt_const (0 : ℝ) test)
    have hd := (line_deriv ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) dir).clm_apply
      (ht dir test htest)
    have heq : (fun time => pairing (grad field (line dir time)) test) =ᶠ[𝓝 0]
        (fun time => fderiv ℝ field (line dir time) (tangent (line dir time) test)) := by
      have he := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
      have hc : Tendsto (line dir) (𝓝 0) (𝓝 point) := by
        have hc' : Continuous (line dir) := by unfold line; fun_prop
        have h := hc'.continuousAt (x := (0 : ℝ))
        simpa [ContinuousAt, line] using h
      filter_upwards [hc.eventually he] with time hh
      exact grad_pair_tangent field (hh.differentiableAt (by simp)) test
    have h := hg.unique (hd.congr_of_eventuallyEq heq)
    rw [map_smul] at h
    simpa [line, tangent_apply_fixed test htest, sub_eq_add_neg, neg_mul] using h
  rw [hformula left right hr, hformula right left hl,
    (hf.isSymmSndFDerivAt (by simp)).eq left right, real_inner_comm left.2 right.2]

theorem variation_formula {field : Point size → ℝ} (hf : ContDiffAt ℝ ∞ field point)
    (hn : grad field point ≠ 0) (hu : inner ℝ point.2 point.2 = 1) (dir : Point size) :
    normalVariation field point dir = (length (grad field point))⁻¹ •
      perp (unitNormal field point) (tangent point (fderiv ℝ (grad field) point dir)) := by
  let normal := unitNormal field point
  let gradVec := grad field point
  let scalar := (length gradVec)⁻¹
  let change := normalVariation field point dir
  let c := tangent point (fderiv ℝ (grad field) point dir)
  let coeff := fun pos => (length (grad field pos))⁻¹
  have hg : ContDiffAt ℝ ∞ (grad field) point := gradSmoothAt hf
  have hs := (length_smooth hg hn).inv (mt (length_eq_zero _).mp hn)
  have hprod := (line_deriv (field := coeff) (by exact hs.differentiableAt (by simp)) dir).smul
    (line_deriv (hg.differentiableAt (by simp)) dir)
  have he := (line_deriv ((normal_smooth hf hn).differentiableAt (by simp)) dir).unique hprod
  have ht : tangent point gradVec = gradVec := tangent_apply_fixed _ (by
    rw [real_inner_comm]; exact grad_radial_inner hu)
  have hnrad := normal_radial field hu
  have hdecomp : change = fderiv ℝ coeff point dir • gradVec + scalar • c := by
    change tangentLinear point (fderiv ℝ (unitNormal field) point dir) = _
    rw [he]
    simp only [zero_smul, add_zero, map_add, map_smul]
    rw [show tangentLinear point gradVec = gradVec from ht]
    exact add_comm _ _
  have horth : pairing change normal = 0 := by
    have hd := line_deriv ((normal_smooth hf hn).differentiableAt (by simp)) dir
    have hp := deriv_pair hd hd
    have hc : (fun time : ℝ => pairing (unitNormal field (point + time • dir))
        (unitNormal field (point + time • dir))) =ᶠ[𝓝 0] fun _ => 1 := by
      have hc' := (line_deriv (hg.differentiableAt (by simp)) dir).continuousAt
      have hnon : ∀ᶠ time in 𝓝 (0 : ℝ), grad field (point + time • dir) ≠ 0 :=
        hc'.eventually_ne (by simpa using hn)
      filter_upwards [hnon] with time ht
      exact normal_pair_self ht
    have hh := hp.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hc)
    have hh' : pairing (fderiv ℝ (unitNormal field) point dir) normal = 0 := by
      simp only [zero_smul, add_zero] at hh
      rw [pair_comm (unitNormal field point)] at hh
      exact (add_self_eq_zero.mp hh)
    exact (tangent_pair _ _ hnrad).trans hh'
  have hunit : pairing normal normal = 1 := normal_pair_self hn
  have hscalar : scalar ≠ 0 := inv_ne_zero (mt (length_eq_zero _).mp hn)
  have hgn : gradVec = scalar⁻¹ • normal := by
    change gradVec = scalar⁻¹ • (scalar • gradVec)
    rw [smul_smul, inv_mul_cancel₀ hscalar, one_smul]
  rw [hdecomp, hgn] at horth
  simp only [pair_add_left, pair_smul_left, hunit, mul_one] at horth
  change change = scalar • perp normal c
  rw [hdecomp, hgn, smul_smul, show fderiv ℝ coeff point dir * scalar⁻¹ =
    -(scalar * pairing c normal) by linarith]
  simp only [perp, smul_sub, smul_smul, neg_smul]
  abel

end Cartan.AngularCylinder.Contact
