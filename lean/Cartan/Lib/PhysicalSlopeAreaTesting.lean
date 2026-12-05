import Cartan.Lib.PhysicalSlopeCharts
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open MeasureTheory Metric Set

namespace Cartan.PhysicalSlopeAreaTesting

def areaRate (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6))
    (height test : PhysicalDistanceHomotopy.Height dim) : ℝ :=
  deriv (fun step : ℝ => (area (Round.graph (PhysicalSignedTube.surface dim center) normal
    (height + step • test))).toReal) 0

def jetStrip (dim : ℕ) : Set (DivergenceJets.Jet dim) :=
  {jet | jet.1 ∈ ball (0 : Vec dim) 4 ∧ |jet.2.1| < 1 / 1024}

def chartPairing {dim amb : ℕ} (param field : Vec dim → Vec amb) (time : ℝ)
    (trace test : Vec dim → ℝ) : ℝ :=
  ∫ base in ball (0 : Vec dim) 3,
    let jet := DivergenceJets.firstJet trace base
    inner ℝ (PhysicalSlopeCharts.flux param field time jet) (gradient test base) +
      PhysicalSlopeCharts.source param field time jet * test base

end Cartan.PhysicalSlopeAreaTesting
