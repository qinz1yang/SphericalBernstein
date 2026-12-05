import Cartan.Lib.PhysicalSchauderAtlas

noncomputable section

namespace Cartan.PhysicalEulerAtlas

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas

def chartValue {dim amb : ℕ} (chart : Vec dim → Vec amb) (normal : Vec amb → Vec amb)
    (time : ℝ) (graph : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  (source chart normal time (DivergenceJets.firstJet graph point) -
    DivergenceJets.divergence (flux chart normal time) graph point) /
      density chart normal (point, 0, 0)

def field {dim : ℕ} {center : PhysicalCenter}
    (atlas : Atlas (dim + 4) (dim + 6) (centerSet dim center))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (time : ℝ) (height : Height dim) : Height dim :=
  fun point => ∑ index,
    let patch := atlas.patch index
    patch.cutoff point * chartValue patch.chart normal time (height ∘ patch.chart)
      (patch.project (point - patch.origin))

end Cartan.PhysicalEulerAtlas
