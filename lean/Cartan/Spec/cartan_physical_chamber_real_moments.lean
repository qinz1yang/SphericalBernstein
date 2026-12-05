import Cartan.Defs
import Cartan.Lib.PhysicalChamberForms

namespace Cartan.Spec

/-- The two calibrated nonnegative integral certificates imply the corresponding upper bounds on the iterated real interval integrals, preserving the strict bound on the unnormalized squared trace. -/
def cartan_physical_chamber_real_moments : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter), Cartan.physicalMass dim center → let geometry := Cartan.PhysicalChamberForms.geometry dim center; let calibration := Cartan.PhysicalChamberForms.calibration dim; (calibration * Cartan.chamberIntegral (fun beta label => (geometry beta label).density) ≤ (if dim = 4 then 60 else 42)) ∧ calibration * Cartan.chamberIntegral (fun beta label => (geometry beta label).density * (geometry beta label).trace ^ 2) < ((if dim = 4 then 4 else 3) / 10 ^ 12 : ℝ) ^ 2

end Cartan.Spec
