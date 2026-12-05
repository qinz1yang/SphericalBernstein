import Cartan.Lib.RoundNormalTube

/-!
Facts about a parametrization `X` of a hypersurface `P` of the unit sphere with a unit normal `N`:
orthogonality relations and their derivatives, symmetric second derivatives, and the frame
isomorphism `(v, b, c) ↦ dX v + b N + c X`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.NormalTube

open Cartan.Round

variable {n m : ℕ}

theorem clm_apply_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space n →L[ℝ] E) (v : Space n) : A v = ∑ i, v i • A (axis i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, map_smul, axis]

theorem inner_fderiv_eq_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Space n → E} {y : Space n} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    {c : ℝ} (hc : ∀ᶠ b in 𝓝 y, ⟪f b, g b⟫_ℝ = c) (v : Space n) :
    ⟪fderiv ℝ f y v, g y⟫_ℝ = -⟪f y, fderiv ℝ g y v⟫_ℝ := by
  have hd := hf.hasFDerivAt.inner ℝ hg.hasFDerivAt
  have h0 : fderiv ℝ (fun t => ⟪f t, g t⟫_ℝ) y = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => c) hc]; simp
  have := congrArg (fun A => A v) (hd.fderiv.symm.trans h0)
  simp [fderivInnerCLM_apply] at this
  linarith

theorem differentiableAt_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} {y : Space n} (hf : ContDiffAt ℝ 2 f y) (j : Fin n) :
    DifferentiableAt ℝ (fun b => first f b j) y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem second_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} {y : Space n} (hf : ContDiffAt ℝ 2 f y) (i j : Fin n) :
    second f y i j = fderiv ℝ (fderiv ℝ f) y (axis i) (axis j) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y := h1.differentiableAt (by norm_num)
  unfold second first
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem second_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space n → E} {y : Space n} (hf : ContDiffAt ℝ 2 f y) (i j : Fin n) :
    second f y i j = second f y j i := by
  rw [second_eq_fderiv2 hf, second_eq_fderiv2 hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-! ### A chart of the surface -/

/-- The standing hypotheses on a chart `X` with domain `U` of the surface `P` with unit normal `N`. -/
structure IsNormalChart (P : Set (Space (n + 2))) (N : Space (n + 2) → Space (n + 2))
    (X : Space n → Space (n + 2)) (U : Set (Space n)) : Prop where
  param : ParametrizesOn P X U
  sphere : ∀ p ∈ P, ‖p‖ = 1
  unit : UnitNormal n P N

namespace IsNormalChart

variable {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)} {X : Space n → Space (n + 2)}
  {U : Set (Space n)} (h : IsNormalChart P N X U)
include h

theorem isOpen : IsOpen U := h.param.1

theorem mem {y : Space n} (hy : y ∈ U) : X y ∈ P := by
  obtain ⟨_, _, _, _, O, _, himg⟩ := h.param
  have : X y ∈ X '' U := mem_image_of_mem X hy
  rw [himg] at this
  exact this.1

theorem patchAt {y : Space n} (hy : y ∈ U) : (⟨X, y⟩ : Patch n (n + 2)).At P (X y) :=
  ⟨rfl, U, hy, h.param⟩

theorem normalAt {y : Space n} (hy : y ∈ U) : NormalAt (⟨X, y⟩ : Patch n (n + 2)) (N (X y)) :=
  h.unit.2 _ _ (h.patchAt hy)

theorem norm_X {y : Space n} (hy : y ∈ U) : ‖X y‖ = 1 := h.sphere _ (h.mem hy)

theorem norm_N {y : Space n} (hy : y ∈ U) : ‖N (X y)‖ = 1 := (h.normalAt hy).1

theorem inner_X_N {y : Space n} (hy : y ∈ U) : ⟪X y, N (X y)⟫_ℝ = 0 := (h.normalAt hy).2.1

theorem inner_first_N {y : Space n} (hy : y ∈ U) (i : Fin n) :
    ⟪first X y i, N (X y)⟫_ℝ = 0 := (h.normalAt hy).2.2 i

theorem inner_X_X {y : Space n} (hy : y ∈ U) : ⟪X y, X y⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_X hy]; norm_num

theorem inner_N_N {y : Space n} (hy : y ∈ U) : ⟪N (X y), N (X y)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, h.norm_N hy]; norm_num

theorem contDiffAt_X {y : Space n} (hy : y ∈ U) : ContDiffAt ℝ ∞ X y :=
  h.param.2.1.contDiffAt (h.isOpen.mem_nhds hy)

theorem contDiffAt_N {y : Space n} (hy : y ∈ U) : ContDiffAt ℝ ∞ (N ∘ X) y :=
  h.unit.1 _ _ (h.patchAt hy)

theorem contDiffAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space (n + 2) → E} (hf : SmoothAlong n P f) {y : Space n} (hy : y ∈ U) :
    ContDiffAt ℝ ∞ (f ∘ X) y := hf _ _ (h.patchAt hy)

theorem contDiffOn_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space (n + 2) → E} (hf : SmoothAlong n P f) : ContDiffOn ℝ ∞ (f ∘ X) U :=
  fun _ hy => (h.contDiffAt_comp hf hy).contDiffWithinAt

theorem contDiffOn_N : ContDiffOn ℝ ∞ (N ∘ X) U := fun _ hy => (h.contDiffAt_N hy).contDiffWithinAt

theorem contDiffOn_X : ContDiffOn ℝ ∞ X U := h.param.2.1

theorem injective_fderiv {y : Space n} (hy : y ∈ U) : Function.Injective (fderiv ℝ X y) :=
  h.param.2.2.1 y hy

theorem diffX {y : Space n} (hy : y ∈ U) : DifferentiableAt ℝ X y :=
  (h.contDiffAt_X hy).differentiableAt (by simp)

theorem diffN {y : Space n} (hy : y ∈ U) : DifferentiableAt ℝ (N ∘ X) y :=
  (h.contDiffAt_N hy).differentiableAt (by simp)

theorem eventually_mem {y : Space n} (hy : y ∈ U) : ∀ᶠ b in 𝓝 y, b ∈ U :=
  h.isOpen.mem_nhds hy

/-- `⟪dX v, X⟫ = 0`. -/
theorem inner_dX_X {y : Space n} (hy : y ∈ U) (v : Space n) : ⟪fderiv ℝ X y v, X y⟫_ℝ = 0 := by
  have := inner_fderiv_eq_neg (h.diffX hy) (h.diffX hy)
    ((h.eventually_mem hy).mono fun b hb => h.inner_X_X hb) v
  have c := real_inner_comm (X y) (fderiv ℝ X y v)
  linarith

/-- `⟪dN v, N⟫ = 0`. -/
theorem inner_dN_N {y : Space n} (hy : y ∈ U) (v : Space n) :
    ⟪fderiv ℝ (N ∘ X) y v, N (X y)⟫_ℝ = 0 := by
  have := inner_fderiv_eq_neg (f := N ∘ X) (g := N ∘ X) (h.diffN hy) (h.diffN hy)
    ((h.eventually_mem hy).mono fun b hb => h.inner_N_N hb) v
  have c := real_inner_comm (N (X y)) (fderiv ℝ (N ∘ X) y v)
  simp only [Function.comp_apply] at this c ⊢
  linarith

/-- `⟪dX v, N⟫ = 0`. -/
theorem inner_dX_N {y : Space n} (hy : y ∈ U) (v : Space n) :
    ⟪fderiv ℝ X y v, N (X y)⟫_ℝ = 0 := by
  rw [clm_apply_eq_sum, sum_inner]
  exact Finset.sum_eq_zero fun i _ => by
    rw [inner_smul_left]; simp only [mul_eq_zero]; exact Or.inr (h.inner_first_N hy i)

/-- `⟪dN v, X⟫ = 0`. -/
theorem inner_dN_X {y : Space n} (hy : y ∈ U) (v : Space n) :
    ⟪fderiv ℝ (N ∘ X) y v, X y⟫_ℝ = 0 := by
  have := inner_fderiv_eq_neg (f := N ∘ X) (g := X) (h.diffN hy) (h.diffX hy)
    ((h.eventually_mem hy).mono fun b hb => by
      show ⟪N (X b), X b⟫_ℝ = 0
      rw [real_inner_comm]; exact h.inner_X_N hb) v
  rw [this, real_inner_comm]
  simp [h.inner_dX_N hy v]

/-- `⟪dN e_i, X_j⟫ = -⟪N, X_ij⟫`. -/
theorem inner_firstN_firstX {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    ⟪first (N ∘ X) y i, first X y j⟫_ℝ = -⟪N (X y), second X y i j⟫_ℝ := by
  have h2 : ContDiffAt ℝ 2 X y := (h.contDiffAt_X hy).of_le (by simp)
  have := inner_fderiv_eq_neg (f := fun b => first X b j) (g := N ∘ X)
    (differentiableAt_first h2 j) (h.diffN hy)
    ((h.eventually_mem hy).mono fun b hb => h.inner_first_N hb j) (axis i)
  change ⟪second X y i j, N (X y)⟫_ℝ = -⟪first X y j, first (N ∘ X) y i⟫_ℝ at this
  have c1 := real_inner_comm (first (N ∘ X) y i) (first X y j)
  have c2 := real_inner_comm (N (X y)) (second X y i j)
  linarith

/-- `⟪X_ij, X⟫ = -⟪X_i, X_j⟫`. -/
theorem inner_secondX_X {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    ⟪second X y i j, X y⟫_ℝ = -⟪first X y i, first X y j⟫_ℝ := by
  have h2 : ContDiffAt ℝ 2 X y := (h.contDiffAt_X hy).of_le (by simp)
  have := inner_fderiv_eq_neg (f := fun b => first X b j) (g := X)
    (differentiableAt_first h2 j) (h.diffX hy)
    ((h.eventually_mem hy).mono fun b hb => by
      show ⟪first X b j, X b⟫_ℝ = 0
      exact h.inner_dX_X hb _) (axis i)
  change ⟪second X y i j, X y⟫_ℝ = -⟪first X y j, first X y i⟫_ℝ at this
  rw [this, real_inner_comm]

/-- `⟪N_ij, N⟫ = -⟪N_i, N_j⟫`. -/
theorem inner_secondN_N {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    ⟪second (N ∘ X) y i j, N (X y)⟫_ℝ = -⟪first (N ∘ X) y i, first (N ∘ X) y j⟫_ℝ := by
  have h2 : ContDiffAt ℝ 2 (N ∘ X) y := (h.contDiffAt_N hy).of_le (by simp)
  have := inner_fderiv_eq_neg (f := fun b => first (N ∘ X) b j) (g := N ∘ X)
    (differentiableAt_first h2 j) (h.diffN hy)
    ((h.eventually_mem hy).mono fun b hb => by
      show ⟪first (N ∘ X) b j, N (X b)⟫_ℝ = 0
      exact h.inner_dN_N hb _) (axis i)
  change ⟪second (N ∘ X) y i j, N (X y)⟫_ℝ =
    -⟪first (N ∘ X) y j, first (N ∘ X) y i⟫_ℝ at this
  rw [this, real_inner_comm]

theorem secondX_symm {y : Space n} (hy : y ∈ U) (i j : Fin n) :
    second X y i j = second X y j i :=
  second_symm ((h.contDiffAt_X hy).of_le (by simp)) i j

/-! ### The frame map -/

/-- The frame `(v, b, c) ↦ dX v + b N + c X`. -/
def frameMap (N : Space (n + 2) → Space (n + 2)) (X : Space n → Space (n + 2)) (y : Space n) :
    Space n × ℝ × ℝ →L[ℝ] Space (n + 2) :=
  (fderiv ℝ X y).comp (ContinuousLinearMap.fst ℝ _ _) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Space n) (ℝ × ℝ))).smulRight
      (N (X y)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Space n) (ℝ × ℝ))).smulRight
      (X y)

omit h in
theorem frameMap_apply (N : Space (n + 2) → Space (n + 2)) (X : Space n → Space (n + 2))
    (y : Space n) (z : Space n × ℝ × ℝ) :
    frameMap N X y z = fderiv ℝ X y z.1 + z.2.1 • N (X y) + z.2.2 • X y := rfl

theorem frameMap_injective {y : Space n} (hy : y ∈ U) : Function.Injective (frameMap N X y) := by
  have key : ∀ z, frameMap N X y z = 0 → z = 0 := by
    rintro ⟨v, b, c⟩ hz
    rw [frameMap_apply] at hz
    simp only at hz
    have hN := congrArg (fun w => ⟪w, N (X y)⟫_ℝ) hz
    have hX := congrArg (fun w => ⟪w, X y⟫_ℝ) hz
    have cXN := real_inner_comm (X y) (N (X y))
    simp only [inner_add_left, inner_smul_left, h.inner_dX_N hy, h.inner_N_N hy, h.inner_X_N hy,
      h.inner_dX_X hy, h.inner_X_X hy, inner_zero_left, RCLike.conj_to_real] at hN hX
    rw [cXN, h.inner_X_N hy] at hX
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    subst hb hc
    simp only [zero_smul, add_zero] at hz
    have hv : v = 0 := h.injective_fderiv hy (by rw [hz, map_zero])
    simp [hv]
  intro z w hzw
  have := key (z - w) (by rw [map_sub, hzw, sub_self])
  exact sub_eq_zero.mp this

end IsNormalChart

end Cartan.NormalTube
