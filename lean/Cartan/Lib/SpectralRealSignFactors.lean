import Cartan.Lib.SpectralRealComplexification
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

noncomputable section

namespace Cartan.Spectral

open scoped TensorProduct Topology
open ContinuousLinearMap

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] [CompleteSpace Space]

private abbrev Extended (Space : Type*) [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] :=
  (ℂ ⊗[ℝ] Space) →L[ℂ] (ℂ ⊗[ℝ] Space)

local instance : Algebra ℝ (Extended Space) := Algebra.complexToReal

private def extensionAlg : (Space →L[ℝ] Space) →ₐ[ℝ] Extended Space where
  toFun := ContinuousLinearMap.complexify
  map_zero' := complexifyₗᵢ.map_zero
  map_one' := complexify_one
  map_add' := complexify_add
  map_mul' := complexify_mul
  commutes' scalar := by
    ext vec
    induction vec using TensorProduct.inductionOn with
    | tmul coeff vec =>
      change coeff ⊗ₜ[ℝ] (scalar • vec) = (scalar : ℂ) • (coeff ⊗ₜ[ℝ] vec)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul]
    | add left right hl hr => simp only [map_add, hl, hr]

private theorem cfc_in_extension (op : Space →L[ℝ] Space) (fn : ℝ → ℝ) :
    cfc fn op.complexify ∈ extensionAlg.range := by
  let alg : (Space →L[ℝ] Space) →ₐ[ℝ] Extended Space := extensionAlg
  have closed : IsClosed (alg.range : Set (Extended Space)) :=
    (complexifyₗᵢ (H := Space) (K := Space)).isometry.isClosedEmbedding.isClosed_range
  apply cfc_cases (fun val => val ∈ alg.range) op.complexify fn (zero_mem _)
  intro continuousFn selfAdj
  apply ContinuousMap.induction_on_of_compact (p := fun func => cfcHom selfAdj func ∈ alg.range)
  · intro scalar
    change cfcHom selfAdj (algebraMap ℝ _ scalar) ∈ alg.range
    rw [AlgHomClass.commutes]
    exact alg.range.algebraMap_mem scalar
  · rw [cfcHom_id]
    exact ⟨op, rfl⟩
  · rw [star_trivial, cfcHom_id]
    exact ⟨op, rfl⟩
  · intro left right hl hr
    simpa only [map_add] using alg.range.add_mem hl hr
  · intro left right hl hr
    simpa only [map_mul] using alg.range.mul_mem hl hr
  · intro func often
    exact closed.mem_of_frequently_of_tendsto often (cfcHom_continuous selfAdj).continuousAt

theorem exists_real_sign_factors (op : Space →L[ℝ] Space) (hs : IsSelfAdjoint op) :
    ∃ pos neg : Space →L[ℝ] Space, IsSelfAdjoint pos ∧ IsSelfAdjoint neg ∧
      pos * neg = 0 ∧ pos ^ 2 - neg ^ 2 = op ∧
      ∀ other, Commute op other → Commute neg other := by
  let alg : (Space →L[ℝ] Space) →ₐ[ℝ] Extended Space := extensionAlg
  have inj : Function.Injective alg := (complexifyₗᵢ (H := Space) (K := Space)).injective
  let extOp := alg op
  have hsExt : IsSelfAdjoint extOp := complexify_isSelfAdjoint_iff.mpr hs
  let plus := fun val : ℝ => Real.sqrt val
  let minus := fun val : ℝ => Real.sqrt (-val)
  have hcPlus : Continuous plus := Real.continuous_sqrt
  have hcMinus : Continuous minus := Real.continuous_sqrt.comp continuous_neg
  obtain ⟨pos, hpos : alg _ = cfc plus extOp⟩ := cfc_in_extension op plus
  obtain ⟨neg, hneg : alg _ = cfc minus extOp⟩ := cfc_in_extension op minus
  refine ⟨pos, neg, complexify_isSelfAdjoint_iff.mp ?_, complexify_isSelfAdjoint_iff.mp ?_,
    inj ?_, inj ?_, ?_⟩
  · change IsSelfAdjoint (alg pos)
    rw [hpos]
    exact cfc_predicate _ _
  · change IsSelfAdjoint (alg neg)
    rw [hneg]
    exact cfc_predicate _ _
  · rw [map_mul, hpos, hneg, map_zero, ← cfc_mul plus minus extOp hcPlus.continuousOn hcMinus.continuousOn]
    calc
      _ = cfc (fun _ : ℝ => (0 : ℝ)) extOp := cfc_congr fun val _ => by
        rcases le_total 0 val with hv | hv
        · simp [minus, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hv)]
        · simp [plus, Real.sqrt_eq_zero_of_nonpos hv]
      _ = 0 := by simp
  · rw [map_sub, map_pow, map_pow, hpos, hneg,
      ← cfc_pow plus 2 extOp hcPlus.continuousOn hsExt,
      ← cfc_pow minus 2 extOp hcMinus.continuousOn hsExt,
      ← cfc_sub (fun val => plus val ^ 2) (fun val => minus val ^ 2) extOp
        (hcPlus.pow 2).continuousOn (hcMinus.pow 2).continuousOn]
    apply (cfc_congr (g := id) ?_).trans (cfc_id ℝ extOp hsExt)
    intro val _
    rcases le_total 0 val with hv | hv
    · simp [plus, minus, Real.sq_sqrt hv, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hv)]
    · simp [plus, minus, Real.sqrt_eq_zero_of_nonpos hv, Real.sq_sqrt (neg_nonneg.mpr hv)]
  · intro other commute
    apply inj
    simp only [map_mul, hneg]
    exact hsExt.commute_cfc (commute.map alg) minus

end Cartan.Spectral
