import Cartan.Lib.LevelCylinderGeometry

/-!
The cylinder coordinates `(time, angle, direction) ↦ location` on the round sphere:
uniqueness of coordinates, the conformal metric along curves, and the lifted area density
(Proposition 2 of `exposition/Cartan.pdf`, coordinate part).
-/

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

/-! ### Joining two Euclidean vectors -/

def axialPart (dim : ℕ) (y : Space (dim + 6)) : Space dim :=
  WithLp.toLp 2 (fun i => y (Fin.castAdd 6 i))

@[simp] lemma join_apply_castAdd' {a b : ℕ} (x : Space a) (z : Space b) (i : Fin a) :
    join x z (Fin.castAdd b i) = x i := by
  simp [join]

@[simp] lemma join_apply_natAdd' {a b : ℕ} (x : Space a) (z : Space b) (i : Fin b) :
    join x z (Fin.natAdd a i) = z i := by
  simp [join]

lemma inner_join' {a b : ℕ} (x x' : Space a) (z z' : Space b) :
    ⟪join x z, join x' z'⟫_ℝ = ⟪x, x'⟫_ℝ + ⟪z, z'⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, join_apply_castAdd', join_apply_natAdd']

lemma norm_join_sq' {a b : ℕ} (x : Space a) (z : Space b) :
    ‖join x z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_join', real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

lemma join_add' {a b : ℕ} (x x' : Space a) (z z' : Space b) :
    join (x + x') (z + z') = join x z + join x' z' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

lemma join_smul' {a b : ℕ} (c : ℝ) (x : Space a) (z : Space b) :
    join (c • x) (c • z) = c • join x z := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

set_option synthInstance.maxHeartbeats 400000 in
def joinL (a b : ℕ) : (Space a × Space b) →L[ℝ] Space (a + b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => join p.1 p.2
      map_add' := fun p q => join_add' _ _ _ _
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        exact join_smul' c p.1 p.2 }

set_option synthInstance.maxHeartbeats 400000 in
@[simp] lemma joinL_apply {a b : ℕ} (p : Space a × Space b) : joinL a b p = join p.1 p.2 := by
  simp [joinL]

lemma axialPart_join' {dim : ℕ} (x : Space dim) (z : Space 6) : axialPart dim (join x z) = x := by
  ext i
  simp [axialPart]

lemma nonaxial_join' {dim : ℕ} (x : Space dim) (z : Space 6) : nonaxial dim (join x z) = z := by
  ext i
  simp [nonaxial]

lemma join_axialPart_nonaxial' {dim : ℕ} (y : Space (dim + 6)) :
    join (axialPart dim y) (nonaxial dim y) = y := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [axialPart]
  · simp [nonaxial]

/-! ### Hyperbolic helpers -/

lemma tanh_pos_of_pos'' {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)

lemma hasDerivAt_tanh'' (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  have := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert this using 1
  congr 1
  linear_combination (-1:ℝ) * Real.cosh_sq x

lemma hasDerivAt_sech'' (x : ℝ) :
    HasDerivAt (fun y => (Real.cosh y)⁻¹) (-(Real.sinh x) / Real.cosh x ^ 2) x :=
  (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'

/-! ### Uniqueness of the cylinder coordinates -/

theorem location_existsUnique (dim : ℕ) (point : Cartan.Sphere (dim + 5))
    (hp : ‖nonaxial dim point.val‖ ∈ Ioo 0 1) :
    ∃! coord : ℝ × Space 6 × Space dim, 0 < coord.1 ∧ ‖coord.2.1‖ = 1 ∧ ‖coord.2.2‖ = 1 ∧
      location coord.1 coord.2.1 coord.2.2 = point.val := by
  have hy : ‖(point.val : Space (dim + 6))‖ = 1 := by simp
  generalize (point.val : Space (dim + 6)) = y at hy hp ⊢
  obtain ⟨hn0, hn1⟩ := hp
  have hsum : ‖axialPart dim y‖ ^ 2 + ‖nonaxial dim y‖ ^ 2 = 1 := by
    rw [← norm_join_sq', join_axialPart_nonaxial', hy]
    norm_num
  generalize hA : axialPart dim y = A at hsum
  generalize hN : nonaxial dim y = N at hsum hn0 hn1
  have hyAN : y = join A N := by rw [← hA, ← hN, join_axialPart_nonaxial']
  subst hyAN
  have hApos : 0 < ‖A‖ := by
    have : 0 < ‖A‖ ^ 2 := by nlinarith
    rcases (norm_nonneg A).eq_or_lt with h | h
    · rw [← h] at this; norm_num at this
    · exact h
  set n := ‖N‖ with hn
  have key : ∀ t' : ℝ, 0 < t' → Real.tanh t' = ‖A‖ → (Real.cosh t')⁻¹ = n →
      t' = Real.arsinh (‖A‖ / n) := by
    intro t' ht' h1 h2
    have : Real.sinh t' = ‖A‖ / n := by
      rw [← h1, ← h2, Real.tanh_eq_sinh_div_cosh]
      have := Real.cosh_pos t'
      field_simp
    rw [← this, Real.arsinh_sinh]
  set t := Real.arsinh (‖A‖ / n) with ht_def
  have hsinh : Real.sinh t = ‖A‖ / n := Real.sinh_arsinh _
  have hcosh : Real.cosh t = n⁻¹ := by
    rw [ht_def, Real.cosh_arsinh]
    rw [show 1 + (‖A‖ / n) ^ 2 = (n⁻¹) ^ 2 by field_simp; linarith [hsum]]
    exact Real.sqrt_sq (by positivity)
  have htanh : Real.tanh t = ‖A‖ := by
    rw [Real.tanh_eq_sinh_div_cosh, hsinh, hcosh]
    field_simp
  have ht : 0 < t := Real.arsinh_pos_iff.2 (div_pos hApos hn0)
  refine ⟨(t, n⁻¹ • N, ‖A‖⁻¹ • A), ⟨ht, ?_, ?_, ?_⟩, ?_⟩
  · simp only
    rw [norm_smul, norm_inv, norm_norm, ← hn]
    field_simp
  · simp only
    rw [norm_smul, norm_inv, norm_norm]
    field_simp
  · simp only
    unfold location
    rw [htanh, hcosh, inv_inv, smul_smul, smul_smul, mul_inv_cancel₀ hApos.ne',
      mul_inv_cancel₀ hn0.ne', one_smul, one_smul]
  · rintro ⟨t', θ', ω'⟩ ⟨ht', hθ', hω', hloc⟩
    simp only at ht' hθ' hω' hloc
    unfold location at hloc
    have h1 : N = (Real.cosh t')⁻¹ • θ' := by
      have := congrArg (nonaxial dim) hloc
      rw [nonaxial_join', nonaxial_join'] at this
      exact this.symm
    have h2 : A = Real.tanh t' • ω' := by
      have := congrArg (axialPart dim) hloc
      rw [axialPart_join', axialPart_join'] at this
      exact this.symm
    have hn' : (Real.cosh t')⁻¹ = n := by
      rw [hn, h1, norm_smul, hθ', mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (Real.cosh_pos t'))]
    have hA' : Real.tanh t' = ‖A‖ := by
      rw [h2, norm_smul, hω', mul_one, Real.norm_eq_abs, abs_of_pos (tanh_pos_of_pos'' ht')]
    have htt : t' = t := key t' ht' hA' hn'
    subst htt
    have hc := Real.cosh_pos t
    have hth := tanh_pos_of_pos'' ht
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only
      rw [h1, ← hn', inv_inv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    · simp only
      rw [← hA', h2, smul_smul, inv_mul_cancel₀ hth.ne', one_smul]

/-! ### The metric along curves -/

theorem location_deriv_norm_sq (dim : ℕ) (time : ℝ) (angle : Space 6) (direction : Space dim)
    (hangle : ‖angle‖ = 1) (hdir : ‖direction‖ = 1) (rate : ℝ) (angular : Space 6)
    (fiber : Space dim) (h1 : ⟪angular, angle⟫_ℝ = 0) (h2 : ⟪fiber, direction⟫_ℝ = 0) :
    ‖deriv (fun step : ℝ => location (time + step * rate) (angle + step • angular)
        (direction + step • fiber)) 0‖ ^ 2 =
      (rate ^ 2 + ‖angular‖ ^ 2 + Real.sinh time ^ 2 * ‖fiber‖ ^ 2) / Real.cosh time ^ 2 := by
  have hlin : HasDerivAt (fun s : ℝ => time + s * rate) rate 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const rate).const_add time
  have hT : HasDerivAt (fun s : ℝ => Real.tanh (time + s * rate))
      (1 / Real.cosh time ^ 2 * rate) 0 := by
    have := (hasDerivAt_tanh'' (time + 0 * rate)).comp (0:ℝ) hlin
    simp only [zero_mul, add_zero] at this
    exact this
  have hS : HasDerivAt (fun s : ℝ => (Real.cosh (time + s * rate))⁻¹)
      (-(Real.sinh time) / Real.cosh time ^ 2 * rate) 0 := by
    have := (hasDerivAt_sech'' (time + 0 * rate)).comp (0:ℝ) hlin
    simp only [zero_mul, add_zero] at this
    exact this
  have hD : HasDerivAt (fun s : ℝ => direction + s • fiber) fiber 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const fiber).const_add direction
  have hA : HasDerivAt (fun s : ℝ => angle + s • angular) angular 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const angular).const_add angle
  have h3 := hT.smul hD
  have h4 := hS.smul hA
  have h5 := (joinL dim 6).hasFDerivAt.comp_hasDerivAt (0:ℝ) (h3.prodMk h4)
  have hfun : (fun step : ℝ => location (time + step * rate) (angle + step • angular)
      (direction + step • fiber)) = (joinL dim 6) ∘ (fun s : ℝ =>
        (Real.tanh (time + s * rate) • (direction + s • fiber),
          (Real.cosh (time + s * rate))⁻¹ • (angle + s • angular))) := by
    funext s
    simp [location]
  have h6 : HasDerivAt ((joinL dim 6) ∘ fun s : ℝ => (Real.tanh (time + s * rate) • (direction + s • fiber),
      (Real.cosh (time + s * rate))⁻¹ • (angle + s • angular))) _ 0 := h5
  rw [hfun, h6.deriv]
  simp only [joinL_apply, zero_mul, add_zero, zero_smul]
  rw [norm_join_sq']
  have hc := Real.cosh_pos time
  have e1 : ‖Real.tanh time • fiber + (1 / Real.cosh time ^ 2 * rate) • direction‖ ^ 2 =
      Real.tanh time ^ 2 * ‖fiber‖ ^ 2 + (1 / Real.cosh time ^ 2 * rate) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h2,
      hdir, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_zero, add_zero, mul_one, mul_pow, sq_abs]
  have e2 : ‖(Real.cosh time)⁻¹ • angular + (-Real.sinh time / Real.cosh time ^ 2 * rate) • angle‖ ^ 2
      = (Real.cosh time)⁻¹ ^ 2 * ‖angular‖ ^ 2 + (-Real.sinh time / Real.cosh time ^ 2 * rate) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h1,
      hangle, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_zero, add_zero, mul_one, mul_pow, sq_abs]
  rw [e1, e2, Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [Real.cosh_sq]
  ring

/-! ### The lifted area density -/

def axialL : Space 7 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 6)

def horizontalL : Space 7 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := horizontal
      map_add' := fun p q => by ext i; simp [horizontal]
      map_smul' := fun c p => by ext i; simp [horizontal] }

@[simp] lemma axialL_apply (p : Space 7) : axialL p = axial p := rfl
@[simp] lemma horizontalL_apply (p : Space 7) : horizontalL p = horizontal p := rfl

lemma inner_space7 (u w : Space 7) :
    ⟪u, w⟫_ℝ = ⟪horizontal u, horizontal w⟫_ℝ + axial u * axial w := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, horizontal, axial, PiLp.toLp_apply]
  simp [mul_comm]

lemma lifted_fderiv (dim : ℕ) (chart : Space 5 → Space 7) (base : Space 5) (direction : Space dim)
    (hd : DifferentiableAt ℝ chart base) (v : Space 5) :
    fderiv ℝ (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction) base v =
      join ((1 / Real.cosh (axial (chart base)) ^ 2 * axial (fderiv ℝ chart base v)) • direction)
        ((Real.cosh (axial (chart base)))⁻¹ • horizontal (fderiv ℝ chart base v) +
          (-(Real.sinh (axial (chart base))) / Real.cosh (axial (chart base)) ^ 2 *
            axial (fderiv ℝ chart base v)) • horizontal (chart base)) := by
  have hD := hd.hasFDerivAt
  have ha : HasFDerivAt (fun c => axial (chart c)) (axialL.comp (fderiv ℝ chart base)) base :=
    axialL.hasFDerivAt.comp base hD
  have hh : HasFDerivAt (fun c => horizontal (chart c)) (horizontalL.comp (fderiv ℝ chart base)) base :=
    horizontalL.hasFDerivAt.comp base hD
  have hT := (hasDerivAt_tanh'' (axial (chart base))).comp_hasFDerivAt base ha
  have hS := (hasDerivAt_sech'' (axial (chart base))).comp_hasFDerivAt base ha
  have h1 := hT.smul_const direction
  have h2 := hS.smul hh
  have h3 := (joinL dim 6).hasFDerivAt.comp base (h1.prodMk h2)
  have hfun : (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction) =
      (joinL dim 6) ∘ (fun c => (Real.tanh (axial (chart c)) • direction,
        (Real.cosh (axial (chart c)))⁻¹ • horizontal (chart c))) := by
    funext c
    simp [location]
  have h4 : HasFDerivAt ((joinL dim 6) ∘ (fun c => (Real.tanh (axial (chart c)) • direction,
      (Real.cosh (axial (chart c)))⁻¹ • horizontal (chart c)))) _ base := h3
  rw [hfun, h4.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, joinL_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, axialL_apply,
    horizontalL_apply, smul_eq_mul]

theorem lifted_area (dim : ℕ) (hdim : 1 ≤ dim) (chart : Space 5 → Space 7) (base : Space 5)
    (direction : Space dim) (hc : ContDiffAt ℝ ∞ chart base) (hax : 0 < axial (chart base))
    (hdir : ‖direction‖ = 1) (hhor : ‖horizontal (chart base)‖ = 1)
    (horth : ∀ index, ⟪horizontal (first chart base index), horizontal (chart base)⟫_ℝ = 0) :
    Real.tanh (axial (chart base)) ^ (dim - 1) * Real.sqrt (metric
      (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction) base).det =
      weight dim (axial (chart base)) * Real.sqrt (metric chart base).det := by
  have hd : DifferentiableAt ℝ chart base := hc.differentiableAt (by simp)
  have hcosh := Real.cosh_pos (axial (chart base))
  have hmet : metric (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction)
      base = (Real.cosh (axial (chart base)))⁻¹ ^ 2 • metric chart base := by
    ext i j
    simp only [metric, first, Matrix.smul_apply, smul_eq_mul]
    rw [lifted_fderiv dim chart base direction hd, lifted_fderiv dim chart base direction hd,
      inner_join', inner_space7 (fderiv ℝ chart base (axis i))]
    have hi := horth i
    have hj := horth j
    simp only [first] at hi hj
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hdir]
    have hj' : ⟪horizontal (chart base), horizontal (fderiv ℝ chart base (axis j))⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hj
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, hi, hj',
      real_inner_self_eq_norm_sq, hhor]
    field_simp
    rw [Real.cosh_sq]
    linear_combination (⟪horizontal (fderiv ℝ chart base (axis i)),
      horizontal (fderiv ℝ chart base (axis j))⟫_ℝ) * Real.cosh_sq (axial (chart base))
  rw [hmet, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
    show ((Real.cosh (axial (chart base)))⁻¹ ^ 2) ^ 5 = ((Real.cosh (axial (chart base)))⁻¹ ^ 5) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  obtain ⟨m, rfl⟩ : ∃ m, dim = m + 1 := ⟨dim - 1, by omega⟩
  simp only [weight, show m + 1 - 1 = m by omega, show m + 1 + 4 = m + 5 by omega,
    Real.tanh_eq_sinh_div_cosh]
  simp only [div_pow, inv_pow]
  field_simp
  ring

theorem coordinateGeometry_holds (dim : ℕ) (hdim : 1 ≤ dim) : CoordinateGeometry dim := by
  refine ⟨fun point hp => location_existsUnique dim point hp, ?_, ?_⟩
  · intro time angle direction _ hangle hdir rate angular fiber h1 h2
    exact location_deriv_norm_sq dim time angle direction hangle hdir rate angular fiber h1 h2
  · intro chart base direction hc hax hdir hhor horth
    exact lifted_area dim hdim chart base direction hc hax hdir hhor horth

end Cartan.Cylinder
