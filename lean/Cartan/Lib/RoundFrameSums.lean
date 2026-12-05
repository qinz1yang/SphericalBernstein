import Cartan.Lib.RoundMeanVector

/-!
Sums over an orthonormal tangent frame expressed as tangential divergences of linear maps,
the ambient gradient field, and Gram-operator expansions.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.RoundVar

open Cartan.Round

local notation "ee" i => EuclideanSpace.single i (1 : ℝ)

section Frame

variable {N : ℕ} {S : Set (Space N)} {y : Space N}

theorem sum_frame_clm (hy : y ∈ S) (Q : Space N →L[ℝ] Space N) :
    ∑ i, ⟪tangentFrame S y hy i, Q (tangentFrame S y hy i)⟫_ℝ =
      tangentialDivergence S (⇑Q) y hy := by
  unfold tangentialDivergence
  simp [ContinuousLinearMap.fderiv]

/-- The normal part as a linear map. -/
def normalCLM (hy : y ∈ S) : Space N →L[ℝ] Space N :=
  ContinuousLinearMap.id ℝ (Space N) - tangentProjection S y hy

theorem normalCLM_apply (hy : y ∈ S) (w : Space N) : normalCLM hy w = normalPart S y hy w := rfl

theorem sum_norm_normalPart (hy : y ∈ S) (L : Space N →L[ℝ] Space N) :
    ∑ i, ‖normalPart S y hy (L (tangentFrame S y hy i))‖ ^ 2 =
      tangentialDivergence S
        ⇑(ContinuousLinearMap.adjoint (normalCLM hy ∘L L) ∘L (normalCLM hy ∘L L)) y hy := by
  rw [← sum_frame_clm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  rfl

theorem tangentProjection_eq_sum (hy : y ∈ S) (w : Space N) :
    tangentProjection S y hy w = ∑ i, ⟪tangentFrame S y hy i, w⟫_ℝ • tangentFrame S y hy i := by
  unfold tangentProjection tangentFrame
  rw [OrthonormalBasis.starProjection_eq_sum_rankOne (stdOrthonormalBasis ℝ (tangentSpace S y hy))]
  simp [InnerProductSpace.rankOne_apply]

theorem sum_cross_frame (hy : y ∈ S) (L : Space N →L[ℝ] Space N) :
    ∑ i, ∑ j, ⟪tangentFrame S y hy i, L (tangentFrame S y hy j)⟫_ℝ *
        ⟪tangentFrame S y hy j, L (tangentFrame S y hy i)⟫_ℝ =
      tangentialDivergence S ⇑(L ∘L tangentProjection S y hy ∘L L) y hy := by
  rw [← sum_frame_clm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [tangentProjection_eq_sum hy, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_right]

end Frame

section Grad

variable {N : ℕ}

/-- The ambient gradient of a real function on `Space N`. -/
def gradE (f : Space N → ℝ) (z : Space N) : Space N := ∑ a, fderiv ℝ f z (ee a) • (ee a)

theorem inner_gradE (f : Space N → ℝ) (z w : Space N) : ⟪gradE f z, w⟫_ℝ = fderiv ℝ f z w := by
  conv_rhs => rw [eucl_expand w]
  rw [map_sum, gradE, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, EuclideanSpace.inner_single_left, map_smul, smul_eq_mul]
  simp [mul_comm]

theorem gradE_contDiff {f : Space N → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    ContDiff ℝ m (gradE f) := by
  unfold gradE
  apply ContDiff.sum
  intro a _
  have h1 : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by push_cast; exact le_rfl)
  exact (h1.clm_apply contDiff_const).smul contDiff_const

end Grad

section Gram

variable {n N : ℕ}

theorem gramOp_inverse_adjoint {A : Space n →L[ℝ] Space N} (hA : Function.Injective A) (z : Space N) :
    Ring.inverse (gramOp A) (ContinuousLinearMap.adjoint A z) =
      ∑ c, (∑ d, (gramM A)⁻¹ c d * ⟪A (ee d), z⟫_ℝ) • (ee c) := by
  conv_lhs => rw [eucl_expand (ContinuousLinearMap.adjoint A z)]
  rw [map_sum]
  simp_rw [map_smul, gramOp_inverse_single hA, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have : (ContinuousLinearMap.adjoint A z) d = ⟪A (ee d), z⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left]
    simp
  rw [this, mul_comm]

end Gram

end Cartan.RoundVar
