import Cartan.Lib.NormalGraphJets

/-!
Positive definiteness of the principal symbol of the normal graph mean curvature, assuming the
parallel chart at the given height is an immersion.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

theorem sum_axis_apply (c : Fin n → ℝ) (j : Fin n) : (∑ i, c i • axis (dim := n) i) j = c j := by
  simp [axis, Pi.single_apply]

namespace IsNormalChart

variable {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)} {X : Space n → Space (n + 2)}
  {U : Set (Space n)} (h : IsNormalChart P N X U)
include h

theorem inner_firstX_dir {y : Space n} (hy : y ∈ U) (a : ℝ) (i : Fin n) :
    ⟪first X y i, normalDirection (X y) (N (X y)) a⟫_ℝ = 0 := by
  simp only [normalDirection, inner_add_right, inner_smul_right]
  have h1 := h.inner_dX_X hy (axis i)
  have h2 := h.inner_dX_N hy (axis i)
  simp only [first] at *
  rw [h1, h2]; ring

theorem inner_firstN_dir {y : Space n} (hy : y ∈ U) (a : ℝ) (i : Fin n) :
    ⟪first (N ∘ X) y i, normalDirection (X y) (N (X y)) a⟫_ℝ = 0 := by
  simp only [normalDirection, inner_add_right, inner_smul_right]
  have h1 := h.inner_dN_X hy (axis i)
  have h2 := h.inner_dN_N hy (axis i)
  simp only [first, Function.comp_apply] at *
  rw [h1, h2]; ring

theorem inner_dir_dir {y : Space n} (hy : y ∈ U) (a : ℝ) :
    ⟪normalDirection (X y) (N (X y)) a, normalDirection (X y) (N (X y)) a⟫_ℝ = 1 := by
  have hXN := h.inner_X_N hy
  have hNX : ⟪N (X y), X y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXN
  simp only [normalDirection, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h.inner_X_X hy, h.inner_N_N hy, hXN, hNX]
  nlinarith [Real.sin_sq_add_cos_sq a]

omit h in
/-- Independence of the parallel tangent vectors from the immersion property. -/
theorem parallel_independent {y : Space n} {a : ℝ}
    (himm : ∀ v, Real.cos a • fderiv ℝ X y v + Real.sin a • fderiv ℝ (N ∘ X) y v = 0 → v = 0)
    (c : Fin n → ℝ)
    (hc : ∑ i, c i • (Real.cos a • first X y i + Real.sin a • first (N ∘ X) y i) = 0) : c = 0 := by
  set v : Space n := ∑ i, c i • axis i
  have hv : Real.cos a • fderiv ℝ X y v + Real.sin a • fderiv ℝ (N ∘ X) y v = 0 := by
    simp only [v, map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [first]
    match_scalars <;> ring
  have := himm v hv
  funext j
  have := congrArg (fun w : Space n => w j) this
  simpa [v, sum_axis_apply] using this

/-- The principal symbol of the graph mean curvature is positive definite. -/
theorem graphSymbol_posDef {y : Space n} (hy : y ∈ U) {u : Space n → ℝ}
    (hu : DifferentiableAt ℝ u y)
    (himm : ∀ v, Real.cos (u y) • fderiv ℝ X y v + Real.sin (u y) • fderiv ℝ (N ∘ X) y v = 0 → v = 0) :
    (graphSymbol X (N ∘ X) u y).PosDef := by
  set a := u y with ha
  set D := normalDirection (X y) (N (X y)) a with hD
  set Y := graphChart X (N ∘ X) u with hYdef
  have hY : ∀ i, first Y y i =
      (Real.cos a • first X y i + Real.sin a • first (N ∘ X) y i) + first u y i • D := by
    intro i
    rw [hYdef, first_graphChart (h.diffX hy) (h.diffN hy) hu i]
    rfl
  have hWD : ∀ c : Fin n → ℝ,
      ⟪∑ i, c i • (Real.cos a • first X y i + Real.sin a • first (N ∘ X) y i), D⟫_ℝ = 0 := by
    intro c
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, h.inner_firstX_dir hy,
      h.inner_firstN_dir hy]
    simp
  have hDD : ⟪D, D⟫_ℝ = 1 := h.inner_dir_dir hy a
  have hsum : ∀ c : Fin n → ℝ, ∑ i, c i • first Y y i =
      ∑ i, c i • (Real.cos a • first X y i + Real.sin a • first (N ∘ X) y i) +
        (∑ i, c i * first u y i) • D := by
    intro c
    simp only [hY, smul_add, Finset.sum_add_distrib, Finset.sum_smul, smul_smul]
  have hli : LinearIndependent ℝ (fun i => first Y y i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hsum] at hc
    have h1 : (∑ i, c i * first u y i) = 0 := by
      have := congrArg (fun w => ⟪w, D⟫_ℝ) hc
      simp only [inner_add_left, inner_smul_left, hWD, hDD, inner_zero_left,
        RCLike.conj_to_real] at this
      linarith
    rw [h1, zero_smul, add_zero] at hc
    have := IsNormalChart.parallel_independent himm c hc
    intro i; rw [this]; rfl
  have hg : (metric Y y).PosDef := by
    have : metric Y y = Matrix.gram ℝ (fun i => first Y y i) := by ext i j; rfl
    rw [this]; exact Matrix.posDef_gram_of_linearIndependent hli
  have hdet : IsUnit (metric Y y).det := (Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit
  set Pr := D - tangentPart Y y D with hPr
  have hPY : ∀ k, ⟪Pr, first Y y k⟫_ℝ = 0 := by
    intro k
    rw [hPr, inner_sub_left, inner_tangentPart_first Y y hdet D k, real_inner_comm]; ring
  have hPrD : ⟪Pr, D⟫_ℝ = ‖Pr‖ ^ 2 := by
    have e : D = Pr + tangentPart Y y D := by rw [hPr]; abel
    have h0 : ⟪Pr, tangentPart Y y D⟫_ℝ = 0 := by
      unfold tangentPart; rw [inner_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [inner_smul_right, hPY k, mul_zero]
    calc ⟪Pr, D⟫_ℝ = ⟪Pr, Pr + tangentPart Y y D⟫_ℝ := by rw [← e]
      _ = ‖Pr‖ ^ 2 := by rw [inner_add_right, real_inner_self_eq_norm_sq, h0, add_zero]
  have hPr0 : Pr ≠ 0 := by
    intro h0
    have hDt : D = tangentPart Y y D := by rw [hPr] at h0; exact sub_eq_zero.mp h0
    set c := tangentCoeffs Y y D
    have hDsum : D = ∑ i, c i • first Y y i := hDt
    rw [hsum] at hDsum
    have h1 : (∑ i, c i * first u y i) = 1 := by
      have := congrArg (fun w => ⟪w, D⟫_ℝ) hDsum
      simp only [inner_add_left, inner_smul_left, hWD, hDD, RCLike.conj_to_real] at this
      linarith
    rw [h1, one_smul] at hDsum
    have hW : ∑ i, c i • (Real.cos a • first X y i + Real.sin a • first (N ∘ X) y i) = 0 := by
      have := congrArg (fun w => w - D) hDsum
      simpa using this.symm
    have := IsNormalChart.parallel_independent himm c hW
    rw [this] at h1; simp at h1
  have hnorm : 0 < ‖Pr‖ := norm_pos_iff.mpr hPr0
  have hcoef : ⟪graphNormal X (N ∘ X) u y, normalDirection (X y) ((N ∘ X) y) (u y)⟫_ℝ = ‖Pr‖ := by
    show ⟪‖Pr‖⁻¹ • Pr, D⟫_ℝ = ‖Pr‖
    rw [inner_smul_left, hPrD]
    simp only [RCLike.conj_to_real]
    field_simp
  unfold graphSymbol
  simp only
  rw [hcoef]
  exact hg.inv.smul hnorm

end IsNormalChart

end Cartan.NormalTube
