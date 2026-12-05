import Cartan.Lib.EuclideanGraphSlopeEnergy
import Cartan.Lib.ScalarSlopeEquationSmoothness

noncomputable section

open Set MeasureTheory InnerProductSpace DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Topology

namespace Cartan.TerminalMinimalGraphCharts

open DivergenceJets EuclideanGraphSlopeEnergy ScalarSlopeEquationSmoothness

variable {dim : ℕ} {domain : Set (Space dim)} {graph : Space dim → ℝ}

theorem smooth_of_weak_prescribed_graph (dimension : 1 ≤ dim) (openDomain : IsOpen domain)
    (regular : ContDiffOn ℝ 2 graph domain) {bound : ℝ} (slope : ∀ pos ∈ domain, ‖gradient graph pos‖ ≤ bound)
    {source : Jet dim → ℝ} (sourceReg : ContDiff ℝ ∞ source) (equation : WeakEquation domain flux source graph) :
    ContDiffOn ℝ ∞ graph domain := by
  let lower := (Real.sqrt (1 + bound ^ 2))⁻¹ ^ 3
  have lowerPos : 0 < lower := by dsimp [lower]; positivity
  apply smooth_of_holder_two dimension openDomain flux_smooth sourceReg lowerPos (fun pos member => flux_elliptic (slope pos member)) _ equation
  let encoded := scalarLine ∘ graph
  let rhs := scalarLine ∘ (source ∘ firstJet graph)
  have jetReg : ContDiffOn ℝ 1 (firstJet graph) domain := fun pos member =>
    (contDiffAt_firstJet (regular.contDiffAt (openDomain.mem_nhds member))).contDiffWithinAt
  have graphReg : ContDiffOn ℝ 2 encoded domain := scalarLine.toContinuousLinearEquiv.contDiff.comp_contDiffOn regular
  have rhsReg : ContDiffOn ℝ 1 rhs domain := scalarLine.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    ((sourceReg.of_le (by simp)).comp_contDiffOn jetReg)
  have gain : LocalHolder 2 (1 / 2) encoded domain := by
    apply eulerLagrange_isLocallyHolderC2_of_isLocallyHolderC1 dim 1 dimension (1 / 2) (by norm_num) (by norm_num)
      energy lower bound domain encoded rhs lowerPos openDomain energy_smooth
    · intro form small direction
      rw [energy_second, ← norm_lineGradient direction]
      exact flux_elliptic ((norm_lineGradient form).trans_le small) _
    · exact localHolder_of_succ openDomain (by norm_num) (by norm_num) graphReg
    · intro pos member
      rw [← norm_lineGradient, lineGradient_encode ((regular.contDiffAt (openDomain.mem_nhds member)).differentiableAt (by decide))]
      exact slope pos member
    · exact localHolder_of_succ openDomain (by norm_num) (by norm_num) rhsReg
    · intro test testReg compact inside
      let probe := scalarLine.symm ∘ test
      have probeReg : ContDiff ℝ 1 probe := scalarLine.symm.toContinuousLinearEquiv.contDiff.comp testReg
      have original := equation probe probeReg (compact.comp_left scalarLine.symm.map_zero)
        ((tsupport_comp_subset scalarLine.symm.map_zero test).trans inside)
      calc
        _ = ∫ pos in domain, fderiv ℝ probe pos (flux (gradient graph pos)) := by
          apply setIntegral_congr_fun openDomain.measurableSet
          intro pos member
          change fderiv ℝ energy (fderiv ℝ (scalarLine ∘ graph) pos) (fderiv ℝ test pos) = _
          rw [energy_first, lineGradient_encode ((regular.contDiffAt (openDomain.mem_nhds member)).differentiableAt (by decide)),
            lineGradient_decode (testReg.differentiable one_ne_zero pos), real_inner_comm, inner_gradient_left]
        _ = _ := original.trans (congrArg Neg.neg (setIntegral_congr_fun openDomain.measurableSet (fun pos _ => by
          change source (firstJet graph pos) * scalarLine.symm (test pos) = inner ℝ (test pos) (scalarLine (source (firstJet graph pos)))
          rw [← scalarLine.apply_symm_apply (test pos), scalarLine.inner_map_map, scalarLine.symm_apply_apply]
          simp [RCLike.inner_apply])))
  apply localHolder_congr openDomain _ (localHolder_smooth_comp (value := encoded) (transform := scalarLine.symm)
    openDomain isOpen_univ (mapsTo_univ ..) (by norm_num) (by norm_num) gain scalarLine.symm.toContinuousLinearEquiv.contDiff.contDiffOn)
  exact fun pos _ => (scalarLine.symm_apply_apply _).symm

end Cartan.TerminalMinimalGraphCharts
