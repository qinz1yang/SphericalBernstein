import Cartan.Lib.RoundFrameSums

/-!
Pointwise chart identities for the second variation of a closed round hypersurface under a
normal graph deformation.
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

/-- Derivative of an ambient field along a chart, when it agrees with `u ν` on the surface. -/
theorem fderiv_normal_field_chart (hsph : ∀ y ∈ S, ‖y‖ = 1) (hpar : ParametrizesOn S X D)
    (hb : b ∈ D) {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
    {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u) {V : Space (n + 2) → Space (n + 2)}
    (hV : DifferentiableAt ℝ V (X b)) (hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u (X b') • ν (X b'))
    (v : Space n) :
    fderiv ℝ V (X b) (fderiv ℝ X b v) =
      fderiv ℝ (u ∘ X) b v • ν (X b) + u (X b) • fderiv ℝ (ν ∘ X) b v := by
  have huX : DifferentiableAt ℝ (u ∘ X) b :=
    (hu _ _ (chart_patchAt hpar hb)).differentiableAt (by simp)
  have hνX := normal_chart_differentiableAt hsph hν hpar hb
  have hZ : ∀ᶠ b' in 𝓝 b, V (X b') = ((u ∘ X) • (ν ∘ X)) b' := by
    filter_upwards [hVX] with b' hb'
    simpa using hb'
  rw [fderiv_ambient_chart hpar hb hV hZ, fderiv_smul huX hνX]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.smul_apply, Function.comp_apply]
  exact add_comm _ _

variable (hsph : ∀ y ∈ S, ‖y‖ = 1) (hS : IsCompact S) (hpar : ParametrizesOn S X D) (hb : b ∈ D)
  (hy : X b ∈ S) {ν : Space (n + 2) → Space (n + 2)} (hν : UnitNormal n S ν)
  {u : Space (n + 2) → ℝ} (hu : SmoothAlong n S u) {V : Space (n + 2) → Space (n + 2)}
  (hV : DifferentiableAt ℝ V (X b)) (hVX : ∀ᶠ b' in 𝓝 b, V (X b') = u (X b') • ν (X b'))
include hsph hpar hb hν hu hV hVX

theorem inner_tangent_fderiv_normal_field (i j : Fin n) :
    ⟪fderiv ℝ X b (ee i), fderiv ℝ V (X b) (fderiv ℝ X b (ee j))⟫_ℝ =
      -(u (X b) * ⟪fderiv ℝ (fderiv ℝ X) b (ee j) (ee i), ν (X b)⟫_ℝ) := by
  rw [fderiv_normal_field_chart hsph hpar hb hν hu hV hVX, inner_add_right, inner_smul_right,
    inner_smul_right, inner_fderiv_chart_eq_zero_of (normal_at_chart hsph hν hpar hb).2.2,
    normal_fderiv_tangent hsph hν hpar hb]
  ring

include hS hy in
theorem normalPart_fderiv_normal_field (v : Space n) :
    normalPart S (X b) hy (fderiv ℝ V (X b) (fderiv ℝ X b v)) =
      fderiv ℝ (u ∘ X) b v • ν (X b) := by
  have hN := normal_at_chart hsph hν hpar hb
  rw [normalPart_chart hsph hS hpar hb hy hN, fderiv_normal_field_chart hsph hpar hb hν hu hV hVX]
  have h1 : ⟪ν (X b), ν (X b)⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN.1]; norm_num
  have h2 : ⟪ν (X b), X b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hN.2.1
  have h3 := normal_fderiv_perp_normal hsph hν hpar hb v
  have h4 : ⟪fderiv ℝ (ν ∘ X) b v, X b⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact normal_fderiv_perp_point hsph hν hpar hb v
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_add_left, inner_smul_left,
    inner_smul_left, h1, h2, h3, h4]
  simp

include hS hy in
theorem sum_normalPart_sq :
    ∑ i, ‖normalPart S (X b) hy (fderiv ℝ V (X b) (tangentFrame S (X b) hy i))‖ ^ 2 =
      ∑ i, ∑ j, (metric X b)⁻¹ i j * (fderiv ℝ (u ∘ X) b (ee i) * fderiv ℝ (u ∘ X) b (ee j)) := by
  rw [sum_norm_normalPart, tangentialDivergence_chart hS hpar hb hy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.comp_apply, normalCLM_apply, first_eq]
  rw [normalPart_fderiv_normal_field hsph hS hpar hb hy hν hu hV hVX,
    normalPart_fderiv_normal_field hsph hS hpar hb hy hν hu hV hVX, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, (normal_at_chart hsph hν hpar hb).1]
  simp

end Cartan.RoundVar
