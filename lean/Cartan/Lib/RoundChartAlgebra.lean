import Cartan.Lib.RoundSurfaceBridge

/-!
Linear algebra linking the operator formulas of `Cartan.EuclidVar` (Gram operator
`Aᵀ A` of a chart differential `A`) with the matrix formulas of `Cartan.Round`
(`metric`, `mean`, ...).
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

variable {n N : ℕ}

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

/-- The Gram matrix of a linear map out of `Space n`. -/
def gramM (A : Space n →L[ℝ] Space N) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪A (ee i), A (ee j)⟫_ℝ

/-- The Gram operator. -/
def gramOp (A : Space n →L[ℝ] Space N) : Space n →L[ℝ] Space n :=
  ContinuousLinearMap.adjoint A ∘L A

theorem metric_eq_gramM (X : Space n → Space N) (b : Space n) :
    metric X b = gramM (fderiv ℝ X b) := rfl

theorem gramOp_isUnit {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) :
    IsUnit (gramOp A) :=
  (gram_inverse_range_starProjection n N _ A hA rfl).1

theorem gramOp_inverse_symm {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) (v w : Space n) :
    ⟪Ring.inverse (gramOp A) v, w⟫_ℝ = ⟪v, Ring.inverse (gramOp A) w⟫_ℝ :=
  (gram_inverse_range_starProjection n N _ A hA rfl).2.1 v w

theorem gramOp_inverse_cancel {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) (v : Space n) :
    gramOp A (Ring.inverse (gramOp A) v) = v := by
  have h := Ring.mul_inverse_cancel _ (gramOp_isUnit hA)
  exact DFunLike.congr_fun h v

theorem starProjection_range_eq {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) :
    (LinearMap.range A.toLinearMap).starProjection =
      A ∘L Ring.inverse (gramOp A) ∘L ContinuousLinearMap.adjoint A :=
  (gram_inverse_range_starProjection n N _ A hA rfl).2.2

theorem eucl_expand (v : Space n) : v = ∑ i, v i • (ee i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp

theorem inner_A_single_gramOp (A : Space n →L[ℝ] Space N) (i : Fin n) (v : Space n) :
    ⟪A (ee i), A v⟫_ℝ = (gramOp A v) i := by
  rw [gramOp, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    EuclideanSpace.inner_single_left]
  simp

theorem gramM_mul_inverse {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) :
    gramM A * Matrix.of (fun i j => (Ring.inverse (gramOp A) (ee j)) i) = 1 := by
  ext k j
  rw [Matrix.mul_apply]
  simp only [gramM, Matrix.of_apply]
  have : ∑ i, ⟪A (ee k), A (ee i)⟫_ℝ * (Ring.inverse (gramOp A) (ee j)) i =
      ⟪A (ee k), A (Ring.inverse (gramOp A) (ee j))⟫_ℝ := by
    conv_rhs => rw [eucl_expand (Ring.inverse (gramOp A) (ee j))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [this, inner_A_single_gramOp, gramOp_inverse_cancel hA]
  simp [Matrix.one_apply]

theorem gramM_inv_eq {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) :
    (gramM A)⁻¹ = Matrix.of (fun i j => (Ring.inverse (gramOp A) (ee j)) i) :=
  Matrix.inv_eq_right_inv (gramM_mul_inverse hA)

theorem gramOp_inverse_single {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) (j : Fin n) :
    Ring.inverse (gramOp A) (ee j) = ∑ i, (gramM A)⁻¹ i j • (ee i) := by
  rw [gramM_inv_eq hA]
  exact eucl_expand _

theorem gramM_inv_symm {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) (i j : Fin n) :
    (gramM A)⁻¹ i j = (gramM A)⁻¹ j i := by
  rw [gramM_inv_eq hA]
  simp only [Matrix.of_apply]
  have h1 := gramOp_inverse_symm hA (ee j) (ee i)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h1
  simpa using h1

/-- The basic trace identity. -/
theorem trace_gram_eq_sum {A : Space n →L[ℝ] Space N} (hA : Function.Injective A)
    (L : Space N →L[ℝ] Space N) :
    LinearMap.trace ℝ (Space n) (Ring.inverse (gramOp A) ∘L ContinuousLinearMap.adjoint A ∘L
        L ∘L A).toLinearMap =
      ∑ i, ∑ j, (gramM A)⁻¹ i j * ⟪A (ee i), L (A (ee j))⟫_ℝ := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  calc ⟪ee j, Ring.inverse (gramOp A) (ContinuousLinearMap.adjoint A (L (A (ee j))))⟫_ℝ
      = ⟪Ring.inverse (gramOp A) (ee j), ContinuousLinearMap.adjoint A (L (A (ee j)))⟫_ℝ :=
        (gramOp_inverse_symm hA _ _).symm
    _ = ⟪A (Ring.inverse (gramOp A) (ee j)), L (A (ee j))⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = _ := by
        rw [gramOp_inverse_single hA, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, inner_smul_left]
        simp

/-- The Spec-side quantities. -/
theorem first_eq (X : Space n → Space N) (b : Space n) (i : Fin n) :
    first X b i = fderiv ℝ X b (ee i) := rfl

theorem second_eq {X : Space n → Space N} {b : Space n}
    (h : DifferentiableAt ℝ (fderiv ℝ X) b) (row col : Fin n) :
    second X b row col = fderiv ℝ (fderiv ℝ X) b (ee row) (ee col) := by
  unfold second first
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp [axis]

end Cartan.RoundVar
