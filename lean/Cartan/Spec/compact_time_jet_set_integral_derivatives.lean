import Cartan.Defs
import Cartan.Lib.RoundGramVariation

namespace Cartan.Spec

/-- For a compact set of finite measure with a continuous time jet on a collar of zero, the first and second derivatives of the set integral are the integrals of the corresponding time derivatives. -/
def compact_time_jet_set_integral_derivatives : Prop :=
  ∀ (Point : Type) [MetricSpace Point] [MeasurableSpace Point] [BorelSpace Point] (carrier : Set Point) (measure : MeasureTheory.Measure Point) (family : Point → ℝ → ℝ) (radius : ℝ), IsCompact carrier → measure carrier < ⊤ → 0 < radius → Cartan.RoundGramVariation.ContinuousTimeJetOn family carrier radius → HasDerivAt (fun time => MeasureTheory.integral (measure.restrict carrier) (fun point => family point time)) (MeasureTheory.integral (measure.restrict carrier) (fun point => deriv (family point) 0)) 0 ∧ HasDerivAt (deriv (fun time => MeasureTheory.integral (measure.restrict carrier) (fun point => family point time))) (MeasureTheory.integral (measure.restrict carrier) (fun point => deriv (deriv (family point)) 0)) 0

end Cartan.Spec
