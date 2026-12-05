import Cartan.Lib.GaussianSectionMap
import Cartan.Lib.NormalGraphJacobi

/-!
For a chart `X` of a surface in `S⁶` with unit normal `N` and the Gaussian chart `Y = gaussMap ∘ X`
at a point of positive height `y`, the horizontal normal `n = horizontal N` is normal to `Y`,
spans the normal line of `Y`, and

  `mean Y n + ⟪Y, n⟫ = (y / √3) * forceAt 0 X N`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round Cartan.NormalTube

variable {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7} {X : Space 5 → Space 7}
  {D : Set (Space 5)}

/-- The first derivative of the Gaussian chart. -/
theorem first_gaussChart {v : Space 5} (hX : DifferentiableAt ℝ X v) (hy : 0 < axial (X v))
    (hY : DifferentiableAt ℝ (gaussMap ∘ X) v) (i : Fin 5) :
    first (gaussMap ∘ X) v i = (Real.sqrt 3 / axial (X v)) • horizontal (first X v i) -
      (Real.sqrt 3 * axial (first X v i) / axial (X v) ^ 2) • horizontal (X v) := by
  apply first_eq_of_line hY
  have hl := hasDerivAt_line hX i
  have ha : HasDerivAt (fun s : ℝ => axial (X (v + s • axis i))) (axial (first X v i)) 0 :=
    axialL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hh : HasDerivAt (fun s : ℝ => horizontal (X (v + s • axis i))) (horizontal (first X v i)) 0 :=
    horizontalL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hy0 : axial (X (v + (0 : ℝ) • axis i)) ≠ 0 := by simpa using hy.ne'
  have hq := (hasDerivAt_const (0 : ℝ) (Real.sqrt 3)).div ha hy0
  have hP := hq.smul hh
  simp only [zero_smul, add_zero] at hP
  have hfun : (fun s : ℝ => (gaussMap ∘ X) (v + s • axis i)) =
      ((fun _ : ℝ => Real.sqrt 3) / fun s : ℝ => axial (X (v + s • axis i))) •
        fun s : ℝ => horizontal (X (v + s • axis i)) := by
    funext s; simp [gaussMap]
  rw [hfun]
  convert hP using 1
  simp only [Pi.div_apply, zero_smul, add_zero]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

section chart

variable (h : IsNormalChart (inSpace surface) normal X D)
include h

theorem inner_split_first_N {u : Space 5} (hu : u ∈ D) (i : Fin 5) :
    ⟪horizontal (first X u i), horizontal (normal (X u))⟫_ℝ =
      -(axial (first X u i) * axial (normal (X u))) := by
  have := h.inner_first_N hu i
  rw [inner_split] at this; linarith

theorem inner_split_X_N {u : Space 5} (hu : u ∈ D) :
    ⟪horizontal (X u), horizontal (normal (X u))⟫_ℝ = -(axial (X u) * axial (normal (X u))) := by
  have := h.inner_X_N hu
  rw [inner_split] at this; linarith

theorem inner_split_first_X {u : Space 5} (hu : u ∈ D) (i : Fin 5) :
    ⟪horizontal (first X u i), horizontal (X u)⟫_ℝ = -(axial (first X u i) * axial (X u)) := by
  have := h.inner_dX_X hu (axis i)
  rw [inner_split] at this
  change ⟪horizontal (first X u i), horizontal (X u)⟫_ℝ + axial (first X u i) * axial (X u) = 0 at this
  linarith

theorem inner_split_X_X {u : Space 5} (hu : u ∈ D) :
    ⟪horizontal (X u), horizontal (X u)⟫_ℝ = 1 - axial (X u) ^ 2 := by
  have := h.inner_X_X hu
  rw [inner_split] at this; linarith

omit h in
theorem inner_split_first_first {u : Space 5} (i j : Fin 5) :
    ⟪horizontal (first X u i), horizontal (first X u j)⟫_ℝ =
      metric X u i j - axial (first X u i) * axial (first X u j) := by
  have := inner_split (first X u i) (first X u j)
  simp only [metric]; linarith

theorem contDiffAt_gaussChart {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) :
    ContDiffAt ℝ ∞ (gaussMap ∘ X) u :=
  (contDiffAt_gaussMap hy.ne').comp u (h.contDiffAt_X hu)

theorem first_gaussChart' {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) (i : Fin 5) :
    first (gaussMap ∘ X) u i = (Real.sqrt 3 / axial (X u)) • horizontal (first X u i) -
      (Real.sqrt 3 * axial (first X u i) / axial (X u) ^ 2) • horizontal (X u) :=
  first_gaussChart (h.diffX hu) hy ((contDiffAt_gaussChart h hu hy).differentiableAt (by simp)) i

/-- The horizontal normal is normal to the Gaussian chart. -/
theorem inner_first_gaussChart_N {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) (i : Fin 5) :
    ⟪first (gaussMap ∘ X) u i, horizontal (normal (X u))⟫_ℝ = 0 := by
  rw [first_gaussChart' h hu hy, inner_sub_left, inner_smul_left, inner_smul_left,
    inner_split_first_N h hu, inner_split_X_N h hu]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- The metric of the Gaussian chart. -/
theorem metric_gaussChart {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) :
    metric (gaussMap ∘ X) u = (3 / axial (X u) ^ 2) • (metric X u +
      (1 / axial (X u) ^ 2) • Matrix.vecMulVec (fun i => axial (first X u i))
        (fun i => axial (first X u i))) := by
  ext i j
  have hi := first_gaussChart' h hu hy i
  have hj := first_gaussChart' h hu hy j
  simp only [metric] at *
  rw [hi, hj]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have e1 := inner_split_first_first (X := X) (u := u) i j
  have e2 := inner_split_first_X h hu i
  have e3 : ⟪horizontal (X u), horizontal (first X u j)⟫_ℝ = -(axial (first X u j) * axial (X u)) := by
    rw [real_inner_comm]; exact inner_split_first_X h hu j
  have e4 := inner_split_X_X h hu
  have e5 : ⟪horizontal (X u), horizontal (first X u i)⟫_ℝ = -(axial (first X u i) * axial (X u)) := by
    rw [real_inner_comm]; exact inner_split_first_X h hu i
  have e6 : ⟪horizontal (first X u j), horizontal (X u)⟫_ℝ = -(axial (first X u j) * axial (X u)) :=
    inner_split_first_X h hu j
  rw [e1, e2, e3, e4]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hc := sqrt3_sq
  have hy0 := hy.ne'
  generalize Real.sqrt 3 = c at hc ⊢
  rw [← hc]
  field_simp
  ring


theorem eventually_positive {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) :
    ∀ᶠ v in 𝓝 u, v ∈ D ∧ 0 < axial (X v) :=
  (h.eventually_mem hu).and
    ((axialL.continuous.continuousAt.comp (h.contDiffAt_X hu).continuousAt).eventually
      (lt_mem_nhds hy))

/-- The second fundamental form of the Gaussian chart against the horizontal normal. -/
theorem secondForm_gaussChart {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) (r k : Fin 5) :
    ⟪second (gaussMap ∘ X) u r k, horizontal (normal (X u))⟫_ℝ =
      Real.sqrt 3 / axial (X u) * ⟪second X u r k, normal (X u)⟫_ℝ := by
  set n := horizontal (normal (X u)) with hn
  set b := axial (normal (X u)) with hb
  have hFD : (fun v => ⟪first (gaussMap ∘ X) v k, n⟫_ℝ) =ᶠ[𝓝 u] fun v =>
      Real.sqrt 3 / axial (X v) * ⟪horizontal (first X v k), n⟫_ℝ -
        Real.sqrt 3 * axial (first X v k) / axial (X v) ^ 2 * ⟪horizontal (X v), n⟫_ℝ := by
    filter_upwards [eventually_positive h hu hy] with v hv
    rw [first_gaussChart' h hv.1 hv.2 k, inner_sub_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
  have hYc : ContDiffAt ℝ ((1 : ℕ) + 1) (gaussMap ∘ X) u :=
    (contDiffAt_gaussChart h hu hy).of_le (by norm_num)
  have hGd : DifferentiableAt ℝ (fun v => first (gaussMap ∘ X) v k) u :=
    (contDiffAt_first (m := 1) hYc k).differentiableAt (by simp)
  have hsec : ⟪second (gaussMap ∘ X) u r k, n⟫_ℝ =
      first (fun v => ⟪first (gaussMap ∘ X) v k, n⟫_ℝ) u r := by
    symm
    apply first_eq_of_line (hGd.inner ℝ (differentiableAt_const n))
    have := (hasDerivAt_line hGd r).inner ℝ (hasDerivAt_const (0 : ℝ) n)
    simp only [inner_zero_right, add_zero, zero_add] at this
    exact this
  rw [hsec]
  rw [show first (fun v => ⟪first (gaussMap ∘ X) v k, n⟫_ℝ) u r =
    fderiv ℝ (fun v => ⟪first (gaussMap ∘ X) v k, n⟫_ℝ) u (axis r) from rfl, hFD.fderiv_eq]
  change first (fun v => Real.sqrt 3 / axial (X v) * ⟪horizontal (first X v k), n⟫_ℝ -
        Real.sqrt 3 * axial (first X v k) / axial (X v) ^ 2 * ⟪horizontal (X v), n⟫_ℝ) u r = _
  have hX2 : ContDiffAt ℝ ((1 : ℕ) + 1) X u := (h.contDiffAt_X hu).of_le (by norm_num)
  have hXkd : DifferentiableAt ℝ (fun v => first X v k) u :=
    (contDiffAt_first (m := 1) hX2 k).differentiableAt (by simp)
  have hXl := hasDerivAt_line (h.diffX hu) r
  have hXkl := hasDerivAt_line hXkd r
  have hyl : HasDerivAt (fun s : ℝ => axial (X (u + s • axis r))) (axial (first X u r)) 0 :=
    axialL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXl
  have hykl : HasDerivAt (fun s : ℝ => axial (first X (u + s • axis r) k)) (axial (second X u r k)) 0 :=
    axialL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXkl
  have hαl : HasDerivAt (fun s : ℝ => ⟪horizontal (first X (u + s • axis r) k), n⟫_ℝ)
      ⟪horizontal (second X u r k), n⟫_ℝ 0 := by
    have := (horizontalL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXkl).inner ℝ (hasDerivAt_const (0 : ℝ) n)
    simp only [inner_zero_right, add_zero, zero_add, horizontalL_apply, Function.comp_def] at this
    exact this
  have hβl : HasDerivAt (fun s : ℝ => ⟪horizontal (X (u + s • axis r)), n⟫_ℝ)
      ⟪horizontal (first X u r), n⟫_ℝ 0 := by
    have := (horizontalL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXl).inner ℝ (hasDerivAt_const (0 : ℝ) n)
    simp only [inner_zero_right, add_zero, zero_add, horizontalL_apply, Function.comp_def] at this
    exact this
  have hy0 : axial (X (u + (0 : ℝ) • axis r)) ≠ 0 := by simpa using hy.ne'
  have hy20 : axial (X (u + (0 : ℝ) • axis r)) ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hall := (((hasDerivAt_const (0 : ℝ) (Real.sqrt 3)).div hyl hy0).mul hαl).sub
    ((((hasDerivAt_const (0 : ℝ) (Real.sqrt 3)).mul hykl).div (hyl.pow 2) hy20).mul hβl)
  have hdiff : DifferentiableAt ℝ (fun v => Real.sqrt 3 / axial (X v) * ⟪horizontal (first X v k), n⟫_ℝ -
        Real.sqrt 3 * axial (first X v k) / axial (X v) ^ 2 * ⟪horizontal (X v), n⟫_ℝ) u :=
    (hGd.inner ℝ (differentiableAt_const n)).congr_of_eventuallyEq hFD.symm
  rw [first_eq_of_line hdiff hall]
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, zero_smul, add_zero,
    zero_mul, zero_sub, zero_add, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  -- the relations
  have R1 := inner_split_first_N h hu k
  have R2 := inner_split_X_N h hu
  have R3 := inner_split_first_N h hu r
  have R4 : ⟪horizontal (second X u r k), n⟫_ℝ =
      ⟪second X u r k, normal (X u)⟫_ℝ - axial (second X u r k) * b := by
    rw [inner_split (second X u r k) (normal (X u))]; ring
  change ⟪horizontal (first X u k), n⟫_ℝ = -(axial (first X u k) * b) at R1
  change ⟪horizontal (X u), n⟫_ℝ = -(axial (X u) * b) at R2
  change ⟪horizontal (first X u r), n⟫_ℝ = -(axial (first X u r) * b) at R3
  rw [R1, R2, R3, R4]
  have hy0' := hy.ne'
  generalize Real.sqrt 3 = c
  field_simp
  ring

/-- The tangential coefficient identity `a ⬝ g⁻¹ a = 1 - y² - b²`. -/
theorem axial_coeff_identity {u : Space 5} (hu : u ∈ D) :
    (fun i => axial (first X u i)) ⬝ᵥ ((metric X u)⁻¹ *ᵥ fun i => axial (first X u i)) =
      1 - axial (X u) ^ 2 - axial (normal (X u)) ^ 2 ∧
    0 ≤ 1 - axial (X u) ^ 2 - axial (normal (X u)) ^ 2 := by
  set e : Space 7 := axis (Fin.last 6)
  set y := axial (X u)
  set b := axial (normal (X u))
  set w := e - y • X u - b • normal (X u) with hw
  have he : ∀ p : Space 7, ⟪p, e⟫_ℝ = axial p := fun p => inner_axis_last p
  have heX : ⟪e, X u⟫_ℝ = y := by rw [real_inner_comm, inner_axis_last]
  have heN : ⟪e, normal (X u)⟫_ℝ = b := by rw [real_inner_comm, inner_axis_last]
  have hee : ⟪e, e⟫_ℝ = 1 := by simp [e, axis]
  have hXX := h.inner_X_X hu
  have hNN := h.inner_N_N hu
  have hXN := h.inner_X_N hu
  have hNX : ⟪normal (X u), X u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXN
  have hwX : ⟪w, X u⟫_ℝ = 0 := by
    simp only [hw, inner_sub_left, inner_smul_left, RCLike.conj_to_real, heX, hXX, hNX]; ring
  have hwN : ⟪w, normal (X u)⟫_ℝ = 0 := by
    simp only [hw, inner_sub_left, inner_smul_left, RCLike.conj_to_real, heN, hNN, hXN]; ring
  have hwe : ⟪w, e⟫_ℝ = 1 - y ^ 2 - b ^ 2 := by
    simp only [hw, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hee,
      real_inner_comm e (X u), real_inner_comm e (normal (X u)), heX, heN]
    ring
  have hww : ⟪w, w⟫_ℝ = ⟪w, e⟫_ℝ := by
    calc ⟪w, w⟫_ℝ = ⟪w, e - y • X u - b • normal (X u)⟫_ℝ := by rw [← hw]
      _ = ⟪w, e⟫_ℝ := by simp only [inner_sub_right, inner_smul_right, hwX, hwN]; ring
  have htp := h.eq_tangentPart hu w hwX hwN
  have hcoef : (fun col => ⟪first X u col, w⟫_ℝ) = fun i => axial (first X u i) := by
    funext col
    simp only [hw, inner_sub_right, inner_smul_right, he, h.inner_first_N hu col]
    have : ⟪first X u col, X u⟫_ℝ = 0 := h.inner_dX_X hu (axis col)
    rw [this]; ring
  refine ⟨?_, ?_⟩
  · rw [← hwe]
    conv_rhs => rw [htp]
    unfold tangentPart tangentCoeffs
    rw [hcoef, sum_inner]
    simp only [he, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [axial_smul]
    ring
  · rw [← hwe, ← hww]; exact real_inner_self_nonneg


/-- The inverse metric of the Gaussian chart (Sherman–Morrison). -/
theorem metric_gaussChart_inv {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) :
    (metric (gaussMap ∘ X) u)⁻¹ = (axial (X u) ^ 2 / 3) • ((metric X u)⁻¹ -
      (1 / (1 - axial (normal (X u)) ^ 2)) •
        Matrix.vecMulVec ((metric X u)⁻¹ *ᵥ fun i => axial (first X u i))
          ((metric X u)⁻¹ *ᵥ fun i => axial (first X u i))) := by
  set y := axial (X u)
  set b := axial (normal (X u))
  set g := metric X u
  set G := g⁻¹
  set a : Fin 5 → ℝ := fun i => axial (first X u i)
  set p := G *ᵥ a
  obtain ⟨hq, hq0⟩ := axial_coeff_identity h hu
  have hgu : IsUnit g.det := h.metric_isUnit_det hu
  have hs : 0 < 1 - b ^ 2 := by nlinarith [hy]
  have F1 : ∀ i j, ∑ k, g i k * G k j = (1 : Matrix (Fin 5) (Fin 5) ℝ) i j := by
    intro i j
    have := congrArg (fun A => A i j) (Matrix.mul_nonsing_inv g hgu)
    simpa [Matrix.mul_apply] using this
  have F2 : ∀ i, ∑ k, g i k * p k = a i := by
    intro i
    have : g *ᵥ p = a := by
      simp only [p, Matrix.mulVec_mulVec, G, Matrix.mul_nonsing_inv g hgu, Matrix.one_mulVec]
    have := congrFun this i
    simpa [Matrix.mulVec, dotProduct] using this
  have F3 : ∀ j, ∑ k, a k * G k j = p j := by
    intro j
    simp only [p, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show G k j = G j k from Cartan.NormalTube.metric_inv_symm X u k j]
    ring
  have F4 : ∑ k, a k * p k = 1 - y ^ 2 - b ^ 2 := by rw [← hq]; rfl
  apply Matrix.inv_eq_right_inv
  rw [metric_gaussChart h hu hy]
  ext i j
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hexp : ∑ k, (g i k + 1 / y ^ 2 * (a i * a k)) * (G k j - 1 / (1 - b ^ 2) * (p k * p j)) =
      ∑ k, g i k * G k j - 1 / (1 - b ^ 2) * p j * ∑ k, g i k * p k +
        1 / y ^ 2 * a i * ∑ k, a k * G k j - 1 / y ^ 2 * (1 / (1 - b ^ 2)) * a i * p j *
          ∑ k, a k * p k := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hy0 := hy.ne'
  show ∑ k, 3 / y ^ 2 * (g i k + 1 / y ^ 2 * (a i * a k)) *
      (y ^ 2 / 3 * (G k j - 1 / (1 - b ^ 2) * (p k * p j))) = (1 : Matrix (Fin 5) (Fin 5) ℝ) i j
  have hfac : ∀ k, 3 / y ^ 2 * (g i k + 1 / y ^ 2 * (a i * a k)) *
      (y ^ 2 / 3 * (G k j - 1 / (1 - b ^ 2) * (p k * p j))) =
      (g i k + 1 / y ^ 2 * (a i * a k)) * (G k j - 1 / (1 - b ^ 2) * (p k * p j)) := by
    intro k; field_simp
  rw [Finset.sum_congr rfl fun k _ => hfac k, hexp, F1, F2, F3, F4]
  have hs0 := hs.ne'
  by_cases hij : i = j
  · subst hij; simp only [Matrix.one_apply_eq]; field_simp; ring
  · simp only [Matrix.one_apply_ne hij]; field_simp; ring

omit h in
theorem mean_smul_normal {d a : ℕ} (chart : Space d → Space a) (u : Space d) (β : ℝ) (w : Space a) :
    mean chart u (β • w) = β * mean chart u w := by
  have : secondForm chart u (β • w) = β • secondForm chart u w := by
    ext i j; simp [secondForm, inner_smul_right]
  simp [mean, shape, this, Matrix.mul_smul, Matrix.trace_smul]

/-- The Gaussian balance identity. -/
theorem gauss_balance {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) :
    mean (gaussMap ∘ X) u (horizontal (normal (X u))) +
        ⟪(gaussMap ∘ X) u, horizontal (normal (X u))⟫_ℝ =
      axial (X u) / Real.sqrt 3 * Cartan.Axial.forceAt 0 ⟨X, u⟩ (normal (X u)) := by
  set g := metric X u
  set G := g⁻¹
  set a : Fin 5 → ℝ := fun i => axial (first X u i)
  set p := G *ᵥ a
  set B := secondForm X u (normal (X u))
  obtain ⟨hq, hq0⟩ := axial_coeff_identity h hu
  have hs : 0 < 1 - axial (normal (X u)) ^ 2 := by nlinarith [hy]
  have hSF : secondForm (gaussMap ∘ X) u (horizontal (normal (X u))) = (Real.sqrt 3 / axial (X u)) • B := by
    ext r k
    simp only [secondForm, Matrix.smul_apply, smul_eq_mul, B]
    exact secondForm_gaussChart h hu hy r k
  have hcoef : Cartan.Round.tangentCoeffs X u (axis (Fin.last 6)) = p := by
    simp only [tangentCoeffs, inner_axis_last]; rfl
  have hbend : Cartan.Axial.bending ⟨X, u⟩ (normal (X u)) =
      (Matrix.vecMulVec p p * B).trace := by
    simp only [Cartan.Axial.bending, hcoef, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [B]; ring
  have hmean : mean (gaussMap ∘ X) u (horizontal (normal (X u))) =
      axial (X u) ^ 2 / 3 * (Real.sqrt 3 / axial (X u)) * (mean X u (normal (X u)) -
        1 / (1 - axial (normal (X u)) ^ 2) * Cartan.Axial.bending ⟨X, u⟩ (normal (X u))) := by
    rw [mean, shape, metric_gaussChart_inv h hu hy, hSF, hbend, mean, shape]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul,
      Matrix.trace_sub, smul_eq_mul]
    ring
  have hYn : ⟪(gaussMap ∘ X) u, horizontal (normal (X u))⟫_ℝ =
      -(Real.sqrt 3 * axial (normal (X u))) := by
    simp only [Function.comp_apply, gaussMap, inner_smul_left, RCLike.conj_to_real]
    rw [inner_split_X_N h hu]
    have hy0 := hy.ne'
    field_simp
  rw [hmean, hYn]
  simp only [Cartan.Axial.forceAt, sub_zero, one_mul]
  have hy0 := hy.ne'
  have hs0 := hs.ne'
  have hc := sqrt3_sq
  have hcpos := sqrt3_pos
  generalize Real.sqrt 3 = c at hc hcpos ⊢
  have hc0 := hcpos.ne'
  rw [← hc]
  field_simp
  ring

/-- The normal line of the Gaussian chart is spanned by the horizontal normal. -/
theorem normal_line {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) {w : Space 6}
    (hw : ∀ i, ⟪first (gaussMap ∘ X) u i, w⟫_ℝ = 0) :
    ∃ β : ℝ, w = β • horizontal (normal (X u)) := by
  set y := axial (X u)
  set W : Space 7 := appendReal w (-⟪horizontal (X u), w⟫_ℝ / y) with hW
  have hWX : ⟪W, X u⟫_ℝ = 0 := by
    rw [inner_split, hW, horizontal_appendReal, axial_appendReal, real_inner_comm]
    field_simp [hy.ne']
    ring
  have hWXi : ∀ i, ⟪W, first X u i⟫_ℝ = 0 := by
    intro i
    have hi := hw i
    rw [first_gaussChart' h hu hy, inner_sub_left, inner_smul_left, inner_smul_left] at hi
    simp only [RCLike.conj_to_real] at hi
    rw [inner_split, hW, horizontal_appendReal, axial_appendReal]
    have hy0 := hy.ne'
    have hc := sqrt3_pos.ne'
    have key : ⟪w, horizontal (first X u i)⟫_ℝ + -⟪horizontal (X u), w⟫_ℝ / y * axial (first X u i) =
        y / Real.sqrt 3 * (Real.sqrt 3 / y * ⟪horizontal (first X u i), w⟫_ℝ -
          Real.sqrt 3 * axial (first X u i) / y ^ 2 * ⟪horizontal (X u), w⟫_ℝ) := by
      have c1 : ⟪w, horizontal (first X u i)⟫_ℝ = ⟪horizontal (first X u i), w⟫_ℝ :=
        real_inner_comm _ _
      rw [c1]; field_simp; ring
    rw [key, hi, mul_zero]
  obtain ⟨⟨v, β, γ⟩, hz⟩ := h.frameMap_surjective hu W
  rw [IsNormalChart.frameMap_apply] at hz
  simp only at hz
  have hdXX := h.inner_dX_X hu v
  have hdXN := h.inner_dX_N hu v
  have hNX : ⟪normal (X u), X u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.inner_X_N hu
  have hγ : γ = 0 := by
    have := congrArg (fun q => ⟪q, X u⟫_ℝ) hz
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hdXX, hNX, h.inner_X_X hu,
      hWX] at this
    linarith
  have hWv : ⟪W, fderiv ℝ X u v⟫_ℝ = 0 := by
    rw [clm_apply_eq_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hWXi i
    simp only [first] at this
    rw [inner_smul_right, this, mul_zero]
  have hv : fderiv ℝ X u v = 0 := by
    have := congrArg (fun q => ⟪q, fderiv ℝ X u v⟫_ℝ) hz
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hWv, hγ, zero_mul,
      add_zero] at this
    rw [← real_inner_comm (normal (X u)), hdXN, mul_zero, add_zero] at this
    exact inner_self_eq_zero.mp (by rw [this])
  refine ⟨β, ?_⟩
  have hW' : W = β • normal (X u) := by rw [← hz, hv, hγ]; simp
  have := congrArg horizontal hW'
  rw [hW, horizontal_appendReal, horizontal_smul] at this
  exact this

/-- Vanishing force gives Gaussian balance against every normal vector. -/
theorem gauss_balance_normal {u : Space 5} (hu : u ∈ D) (hy : 0 < axial (X u)) {w : Space 6}
    (hw : ∀ i, ⟪first (gaussMap ∘ X) u i, w⟫_ℝ = 0) :
    ∃ β : ℝ, mean (gaussMap ∘ X) u w + ⟪(gaussMap ∘ X) u, w⟫_ℝ =
      β * Cartan.Axial.forceAt 0 ⟨X, u⟩ (normal (X u)) := by
  obtain ⟨β, rfl⟩ := normal_line h hu hy hw
  refine ⟨β * (axial (X u) / Real.sqrt 3), ?_⟩
  rw [mean_smul_normal, inner_smul_right, mul_assoc, ← gauss_balance h hu hy]
  ring

end chart

end Cartan.GaussianSection
