import Cartan.Lib.PhysicalSchauderAtlas
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open MeasureTheory Set

namespace Cartan.PhysicalSchauderVariation

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas

def inTube (dim : ℕ) (center : PhysicalCenter) (height : Height dim) : Prop :=
  ∀ point ∈ centerSet dim center, |height point| < 1 / 1024

def fullFirstArea (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6))
    (height test : Height dim) : ℝ :=
  deriv (fun step : ℝ => (Cartan.area (Round.graph (PhysicalSignedTube.surface dim center)
    normal (height + step • test))).toReal / (PatchHausdorffArea.normalization (dim + 4) : ℝ)) 0

def jetStrip {dim : ℕ} (domain : Set (Vec dim)) : Set (DivergenceJets.Jet dim) :=
  {jet | jet.1 ∈ domain ∧ |jet.2.1| < 1 / 1024}

def LiftsTest {dim amb : ℕ} (carrier : Set (Vec amb)) (chart : Vec dim → Vec amb)
    (domain : Set (Vec dim)) (test : Vec dim → ℝ) (extension : Vec amb → ℝ) : Prop :=
  EqOn (extension ∘ chart) test domain ∧ ∀ point ∈ carrier, point ∉ chart '' domain → extension point = 0

def chartTestPairing {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (time : ℝ) (graph : Vec dim → ℝ) (domain : Set (Vec dim)) (test : Vec dim → ℝ) : ℝ :=
  ∫ point in domain, let jet := DivergenceJets.firstJet graph point
                     source chart normal time jet * test point + fderiv ℝ test point (flux chart normal time jet)

end Cartan.PhysicalSchauderVariation
