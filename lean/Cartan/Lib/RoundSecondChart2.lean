import Cartan.Lib.RoundSecondChart

/-!
Further pointwise chart identities for the second variation: the acceleration term, the
squared shape operator term and the Laplacian identity used for integration by parts.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

theorem quad_trace_identity {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, M i j = M j i) :
    ∑ a, ∑ b, M a b * ∑ c, (∑ d, M c d * B b d) * B c a = ((M * B) * (M * B)).trace := by
  have hL : ∑ a, ∑ b, M a b * ∑ c, (∑ d, M c d * B b d) * B c a =
      ∑ a, ∑ b, ∑ c, ∑ d, M a b * B b c * M c d * B d a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hM d c]; ring
  have hR : ((M * B) * (M * B)).trace = ∑ a, ∑ b, ∑ c, ∑ d, M a b * B b c * M c d * B d a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hL, hR]

variable {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)} {D : Set (Space n)}
  {b : Space n}

/-- Divergence of a radial field `c(z) z`. -/
theorem div_radial (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S) (hpar : ParametrizesOn S X D)
    (hb : b ∈ D) (hy : X b ∈ S) {c : Space (n + 2) → ℝ} (hc : DifferentiableAt ℝ c (X b)) :
    tangentialDivergence S (fun z => c z • z) (X b) hy = (n : ℝ) * c (X b) := by
  have hA := chart_inj hpar hb
  have hXd := chart_differentiableAt hpar hb
  have hcX : DifferentiableAt ℝ (c ∘ X) b := hc.comp b hXd
  rw [tangentialDivergence_chart hS hpar hb hy]
  have hterm : ∀ i j, ⟪first X b i, fderiv ℝ (fun z => c z • z) (X b) (first X b j)⟫_ℝ =
      c (X b) * gramM (fderiv ℝ X b) i j := by
    intro i j
    rw [first_eq, first_eq, fderiv_ambient_chart (Y := fun z => c z • z) hpar hb
      (hc.smul differentiableAt_id) (Z := (c ∘ X) • X) (Eventually.of_forall fun b' => rfl),
      fderiv_smul hcX hXd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, Function.comp_apply, inner_add_right, inner_smul_right]
    rw [real_inner_comm (X b), chart_perp hsph hpar hb]
    simp [gramM]
  simp_rw [hterm]
  rw [metric_eq_gramM, mul_comm, ← sum_gramM_inv_gramM hA, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

section Cross

variable (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
  (hy : X b ∈ S) {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
  {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u) {V : Space (n + 2) → Space (n + 2)}
  (hV : DifferentiableAt ℝ V (X b)) (hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u (X b') • ν (X b'))
include hsph hS hpar hb hν hu hV hVX

theorem sum_cross_normal_field :
    ∑ i, ∑ j, ⟪tangentFrame S (X b) hy i, fderiv ℝ V (X b) (tangentFrame S (X b) hy j)⟫_ℝ *
        ⟪tangentFrame S (X b) hy j, fderiv ℝ V (X b) (tangentFrame S (X b) hy i)⟫_ℝ =
      u (X b) ^ 2 * ((shape X b (ν (X b))) * (shape X b (ν (X b)))).trace := by
  have hA := chart_inj hpar hb
  have hP : tangentProjection S (X b) hy = fderiv ℝ X b ∘L Ring.inverse (gramOp (fderiv ℝ X b)) ∘L
      ContinuousLinearMap.adjoint (fderiv ℝ X b) :=
    (gram_inverse_range_starProjection n (n + 2) _ _ hA (tangentSpace_chart hS hpar hb hy)).2.2
  have hBf : ∀ i j, secondForm X b (ν (X b)) i j =
      ⟪fderiv ℝ (fderiv ℝ X) b (ee i) (ee j), ν (X b)⟫_ℝ := by
    intro i j
    simp only [secondForm]
    rw [second_eq (chart_fderiv_differentiableAt hpar hb)]
  have hLA : ∀ i j, ⟪fderiv ℝ X b (ee i), fderiv ℝ V (X b) (fderiv ℝ X b (ee j))⟫_ℝ =
      -(u (X b) * secondForm X b (ν (X b)) j i) := by
    intro i j
    rw [hBf]
    exact inner_tangent_fderiv_normal_field hsph hpar hb hν hu hV hVX i j
  rw [sum_cross_frame, tangentialDivergence_chart hS hpar hb hy]
  have hterm : ∀ a b', ⟪first X b a, fderiv ℝ ⇑(fderiv ℝ V (X b) ∘L tangentProjection S (X b) hy ∘L
      fderiv ℝ V (X b)) (X b) (first X b b')⟫_ℝ = u (X b) ^ 2 * ∑ c,
        (∑ d, (gramM (fderiv ℝ X b))⁻¹ c d * secondForm X b (ν (X b)) b' d) *
          secondForm X b (ν (X b)) c a := by
    intro a b'
    rw [ContinuousLinearMap.fderiv, first_eq, first_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hP, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, gramOp_inverse_adjoint hA, map_sum, map_sum, inner_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, inner_smul_right, hLA a c]
    simp_rw [hLA]
    have : ∑ d, (gramM (fderiv ℝ X b))⁻¹ c d * -(u (X b) * secondForm X b (ν (X b)) b' d) =
        -(u (X b) * ∑ d, (gramM (fderiv ℝ X b))⁻¹ c d * secondForm X b (ν (X b)) b' d) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [this]
    ring
  simp_rw [hterm]
  rw [shape, metric_eq_gramM, ← quad_trace_identity _ _ (gramM_inv_symm hA), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

end Cross

end Cartan.RoundVar
