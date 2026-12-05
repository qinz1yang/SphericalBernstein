import Cartan.Lib.FoldedSmoothCenters

namespace Cartan.FoldedEndpointOrbits

def RegularMeridian (physical : Field (Vec 4)) : Prop :=
  ∀ beta label, interior beta label →
    ContDiffAt ℝ 2 (Function.uncurry physical) (beta, label) ∧
    ‖physical beta label‖ = 1 ∧
    LinearIndependent ℝ (fun index : Fin 2 => derivAxis index physical beta label) ∧
    0 < physical beta label 2 ∧ ∀ index, 0 < gap (physical beta label).ofLp index

def positiveSamples (dim : ℕ) (physical : Field (Vec 4)) : Set (Sphere (dim + 5)) :=
  {point | ∃ beta label, interior beta label ∧ point ∈ Folded.meridianOrbit dim (physical beta label)}

def signedSamples (dim : ℕ) (physical : Field (Vec 4)) : Set (Sphere (dim + 5)) :=
  positiveSamples dim physical ∪ sigma '' positiveSamples dim physical

end Cartan.FoldedEndpointOrbits
