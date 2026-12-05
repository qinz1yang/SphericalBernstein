import Cartan.Lib.FoldedGateJacobiCenterForm
import Cartan.Lib.FoldedGateJacobiCenterGap
import Cartan.Spec.folded_center_hessian_test_gap

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedGateJacobiCenterEstimate

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedGateJacobiJets
open FoldedGateJacobiCore FoldedEnergyTesting FoldedGateJacobiCenterForm

set_option maxHeartbeats 1200000 in
theorem center_gap : Spec.folded_center_hessian_test_gap := by
  intro moving dim dimension param tube cylinder
  have prep := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 zero_lt_one
  obtain ⟨cutoff, pos, uniform⟩ := (FoldedBracketingCoefficients.fine dimension tube cylinder).and prep
  refine ⟨cutoff, pos, ?_⟩
  intro rows force ready sectionMap hess height smooth jet approx bound boundPos tested
  obtain ⟨geom, _, regular, _, budget⟩ := uniform rows force ready
  obtain ⟨positive, small⟩ := FoldedBracketingCoefficients.parameters dimension
  let points := sectionSlice sectionMap
  have finite := closed_memLp positive small geom smooth jet
  let energy := core positive.le regular
  letI : CompleteSpace energy := by
    change CompleteSpace ↥(LinearMap.range (testJet positive.le regular)).topologicalClosure
    infer_instance
  let embed := inclusion positive.le regular
  let vector : energy := ⟨finite.toLp _, (mem_core_iff positive.le regular smooth finite).2 approx⟩
  obtain ⟨limit, nonneg, limits⟩ := uniform_block
  have cap (site : Site) (inside : site ∈ strip) : ‖block points param site‖ ≤ limit :=
    limits _ (budget site.1 site.2 inside.2)
  let bilinear := form positive.le regular nonneg cap
  let restricted := bilinear.bilinearComp energy.subtypeL energy.subtypeL
  let operator : energy →L[ℝ] energy := InnerProductSpace.continuousLinearMapOfBilin restricted
  have innerEq (left right : energy) : inner ℝ (operator left) right = pair points param left.val right.val :=
    InnerProductSpace.continuousLinearMapOfBilin_apply restricted left right
  have adjoint : IsSelfAdjoint operator := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro left right
    change inner ℝ (operator left) right = inner ℝ left (operator right)
    rw [innerEq left right, ← real_inner_comm left (operator right), innerEq right left]
    exact pair_symm _ _
  have normEq (test : chamberTests) : ‖embed test‖ = energyNorm param sectionMap (testField test) := by
    rw [energyNorm, ← norm_test positive.le regular, Real.sqrt_sq (norm_nonneg _)]
  have vecNorm : ‖vector‖ = energyNorm param sectionMap height := by
    change ‖finite.toLp _‖ = _
    rw [energyNorm, ← jet_norm_sq positive.le regular finite, Real.sqrt_sq (norm_nonneg _)]
  let gap : ℝ := 255 / 65536
  have low (test : chamberTests) : Spectral.shiftedValue operator gap (embed test) =
      areaHessian param sectionMap 0 test - gap * energySq param sectionMap (testField test) := by
    rw [Spectral.shiftedValue, innerEq, show ‖embed test‖ ^ 2 = _ from norm_test positive.le regular test]
    rw [← test_diagonal positive regular test]; rfl
  have high (test : chamberTests) : Spectral.shiftedValue operator (-gap) (embed test) =
      areaHessian param sectionMap 0 test + gap * energySq param sectionMap (testField test) := by
    rw [Spectral.shiftedValue, innerEq, show ‖embed test‖ ^ 2 = _ from norm_test positive.le regular test,
      neg_mul, sub_neg_eq_add, ← test_diagonal positive regular test]; rfl
  have bracket : Spectral.BracketsIndex 2 (Spectral.shiftedValue operator gap ∘ embed) (Spectral.shiftedValue operator (-gap) ∘ embed) := by
    simpa only [Function.comp_def, low, high] using hess.center
  rw [← vecNorm]
  apply FoldedGateJacobiCenterGap.dense_test_gap embed (dense_inclusion positive.le regular) operator adjoint (by norm_num [gap]) bracket vector bound boundPos
  intro test unit
  rw [innerEq]
  change |pair (sectionSlice sectionMap) param (finite.toLp _) (testJet positive.le regular test)| ≤ bound
  rw [represents positive regular smooth finite test]
  exact tested test (by rwa [normEq] at unit)

end Cartan.FoldedGateJacobiCenterEstimate
