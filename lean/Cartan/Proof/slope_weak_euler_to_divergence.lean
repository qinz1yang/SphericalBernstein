import Cartan.Spec.slope_weak_euler_to_divergence
import Cartan.Lib.EuclideanWeakEulerTests
import Cartan.Lib.SlopeJetPartialRegularity

noncomputable section

open Metric Set InnerProductSpace
open Cartan.DivergenceJets Cartan.PhysicalSlopeCharts Cartan.PhysicalSlopeAreaTesting

namespace Cartan.Proof

theorem slope_weak_euler_to_divergence : Cartan.Spec.slope_weak_euler_to_divergence := by
  intro dim amb param field densityReg time trace traceReg short weak
  let domain := ball (0 : Vec dim) 3
  let current := flux param field time ∘ firstJet trace
  let forcing := source param field time ∘ firstJet trace
  have stripOpen : IsOpen (jetStrip dim) := (isOpen_ball.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have regular (base : Vec dim) (member : base ∈ domain) :
      ContDiffAt ℝ 1 current base ∧ ContDiffAt ℝ 1 forcing base := by
    have inLarge : base ∈ ball (0 : Vec dim) 4 := ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) member
    have jetReg := contDiffAt_firstJet (order := 1) (traceReg.contDiffAt (isOpen_ball.mem_nhds inLarge))
    have atJet : firstJet trace base ∈ jetStrip dim := ⟨inLarge, short base inLarge⟩
    have atZero : ((base, 0, 0) : Jet dim) ∈ jetStrip dim := ⟨inLarge, by norm_num⟩
    have coeff := SlopeJetPartialRegularity.coefficients_regular (jet := firstJet trace base) time
      (densityReg.contDiffAt (stripOpen.mem_nhds atJet)) (densityReg.contDiffAt (stripOpen.mem_nhds atZero))
    have pairReg : ContDiffAt ℝ 1 (fun pos => (time, firstJet trace pos)) base :=
      contDiffAt_const.prodMk jetReg
    have fluxReg := coeff.1.comp (f := fun pos => (time, firstJet trace pos)) base pairReg
    have forcingReg := coeff.2.comp (f := fun pos => (time, firstJet trace pos)) base pairReg
    exact ⟨fluxReg, forcingReg⟩
  have fieldReg : ContDiffOn ℝ 1 current domain := fun base member =>
    (regular base member).1.contDiffWithinAt
  have sourceCont : ContinuousOn forcing domain := fun base member =>
    (regular base member).2.continuousAt.continuousWithinAt
  have equation := EuclideanWeakEulerTests.fieldDivergence_eq_of_tests isOpen_ball fieldReg sourceCont
    (fun test smooth compact inside => by
      simpa only [chartPairing, inner_gradient_right, conj_trivial, current, forcing, Function.comp_apply]
        using weak test (smooth.of_le (by simp)) compact inside)
  intro base member
  exact (divergence_eq_fieldDivergence ((regular base member).1.differentiableAt one_ne_zero)).trans
    (equation member)

end Cartan.Proof
