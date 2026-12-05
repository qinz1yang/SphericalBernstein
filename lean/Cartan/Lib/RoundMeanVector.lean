import Cartan.Lib.RoundChartGeometry

/-!
The Euclidean mean curvature vector of a round hypersurface and the divergence of
normal variation fields, in chart form.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

variable {n : ℕ} {S : Set (Space (n + 2))} {X : Space n → Space (n + 2)} {D : Set (Space n)}
  {b : Space n}

theorem mean_eq_sum (hpar : ParametrizesOn S X D) (hb : b ∈ D) (ν : Space (n + 2)) :
    mean X b ν = ∑ i, ∑ l, (metric X b)⁻¹ i l *
      ⟪fderiv ℝ (fderiv ℝ X) b (ee l) (ee i), ν⟫_ℝ := by
  unfold mean shape
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold secondForm
  rw [second_eq (chart_fderiv_differentiableAt hpar hb)]

theorem gramM_inv_mul {A : Space n →L[ℝ] Space (n + 2)} (hA : Function.Injective A) :
    (gramM A)⁻¹ * gramM A = 1 :=
  mul_eq_one_comm.mp (by rw [gramM_inv_eq hA]; exact gramM_mul_inverse hA)

theorem sum_gramM_inv_gramM {A : Space n →L[ℝ] Space (n + 2)} (hA : Function.Injective A) :
    ∑ l, ∑ i, (gramM A)⁻¹ i l * gramM A i l = n := by
  have h := congrArg Matrix.trace (gramM_inv_mul hA)
  rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gramM_inv_symm hA i l]

variable (hsph : ∀ y ∈ S, ‖y‖ = 1)
include hsph

theorem meanCurvature_chart (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) {ν : Space (n + 2)} (hν : NormalAt (⟨X, b⟩ : Patch n (n + 2)) ν) :
    meanCurvature S (X b) hy = mean X b ν • ν - (n : ℝ) • X b := by
  have hA := chart_inj hpar hb
  have hT' : tangentSpaceT S (X b) = LinearMap.range (fderiv ℝ X b).toLinearMap := by
    rw [tangentSpace_of_mem hy]; exact tangentSpace_chart hS hpar hb hy
  obtain ⟨W, _, _, hloc⟩ := parametrizesOn_isLocalParametrization hS hpar
  have hloc2 : IsLocalParametrization 2 S D W X := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hloc
    exact ⟨h1, h2, h3.of_le (by exact_mod_cast le_top), h4, h5, h6, h7⟩
  have hII := second_fundamental_form_chart_formula n (n + 2) S D W X hloc2 b hb
  have hH := chart_meanCurvature_eq_normalPart_gram_sum n (n + 2) S (X b) (fderiv ℝ X b)
    (fderiv ℝ (fderiv ℝ X) b) hA hT' hII
  rw [meanCurvature_eq_meanCurvatureT hy, hH, ← normalPart_eq_normalPartT hy,
    normalPart_chart hsph hS hpar hb hy hν]
  set v := ∑ l : Fin n, fderiv ℝ (fderiv ℝ X) b (ee l)
    (Ring.inverse (ContinuousLinearMap.adjoint (fderiv ℝ X b) ∘L fderiv ℝ X b) (ee l)) with hv
  have hexp : ∀ z : Space (n + 2), ⟪v, z⟫_ℝ = ∑ l, ∑ i, (gramM (fderiv ℝ X b))⁻¹ i l *
      ⟪fderiv ℝ (fderiv ℝ X) b (ee l) (ee i), z⟫_ℝ := by
    intro z
    rw [hv, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := gramOp_inverse_single hA l
    unfold gramOp at this
    rw [this, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_left]
    simp
  have h1 : ⟪v, ν⟫_ℝ = mean X b ν := by
    rw [hexp, mean_eq_sum hpar hb, Finset.sum_comm]
    rfl
  have h2 : ⟪v, X b⟫_ℝ = -(n : ℝ) := by
    rw [hexp]
    have : ∀ l i, ⟪fderiv ℝ (fderiv ℝ X) b (ee l) (ee i), X b⟫_ℝ =
        -gramM (fderiv ℝ X b) i l := by
      intro l i
      rw [chart_second_perp hsph hpar hb]
      rfl
    simp_rw [this, mul_neg, Finset.sum_neg_distrib]
    rw [sum_gramM_inv_gramM hA]
  rw [h1, h2, neg_smul, sub_eq_add_neg]

/-- Divergence of a normal variation field `u ν`. -/
theorem div_normal_field (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
    (hy : X b ∈ S) {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u)
    {V : Space (n + 2) → Space (n + 2)} (hV : DifferentiableAt ℝ V (X b))
    (hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u (X b') • ν (X b')) :
    tangentialDivergence S V (X b) hy = -(u (X b) * mean X b (ν (X b))) := by
  have huX : DifferentiableAt ℝ (u ∘ X) b :=
    (hu _ _ (chart_patchAt hpar hb)).differentiableAt (by simp)
  have hνX := normal_chart_differentiableAt hsph hν hpar hb
  rw [tangentialDivergence_chart hS hpar hb hy, mean_eq_sum hpar hb, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hZ : ∀ᶠ b' in 𝓝 b, V (X b') = ((u ∘ X) • (ν ∘ X)) b' := by
    filter_upwards [hVX] with b' hb'
    simpa using hb'
  rw [first_eq, first_eq, fderiv_ambient_chart hpar hb hV hZ,
    fderiv_smul huX hνX]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, inner_smul_right, Function.comp_apply]
  rw [inner_fderiv_chart_eq_zero_of (normal_at_chart hsph hν hpar hb).2.2,
    normal_fderiv_tangent hsph hν hpar hb]
  ring

end Cartan.RoundVar
