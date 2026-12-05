import Cartan.Spec.cartan_moving_forcing_from_nodes
import Cartan.Spec.cartan_moving_forcing_quarter_energy
import Cartan.Spec.cartan_moving_forcing_quarter_trace_gradient
import Cartan.Spec.cartan_moving_forcing_physical_energy
import Cartan.Spec.cartan_moving_forcing_physical_trace_gradient

namespace Cartan.Glue

theorem cartan_moving_forcing_from_nodes :
    Cartan.Spec.cartan_moving_forcing_quarter_energy →
    Cartan.Spec.cartan_moving_forcing_quarter_trace_gradient →
    Cartan.Spec.cartan_moving_forcing_physical_energy →
    Cartan.Spec.cartan_moving_forcing_physical_trace_gradient →
    Cartan.Spec.cartan_moving_forcing_from_nodes := by
  intro hQuarterEnergy hQuarterTraceGradient hPhysicalEnergy hPhysicalTraceGradient
  intro moving hSites hAngle hQuarter hPhysical hIntegral hDerivative hChart param hParam
  rcases hParam with hQuarterParam | hPhysicalParam
  · have hEnergy := hQuarterEnergy moving hSites hAngle hQuarter hPhysical hIntegral
      hDerivative hChart param hQuarterParam
    have hTraceGradient := hQuarterTraceGradient moving hSites hAngle hQuarter hPhysical
      hIntegral hDerivative hChart param hQuarterParam
    simpa [Cartan.Folded.compactForceBounds] using And.intro hEnergy hTraceGradient
  · have hEnergy := hPhysicalEnergy moving hSites hAngle hQuarter hPhysical hIntegral
      hDerivative hChart param hPhysicalParam
    have hTraceGradient := hPhysicalTraceGradient moving hSites hAngle hQuarter hPhysical
      hIntegral hDerivative hChart param hPhysicalParam
    simpa [Cartan.Folded.compactForceBounds] using And.intro hEnergy hTraceGradient

end Cartan.Glue
