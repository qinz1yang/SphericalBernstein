import Cartan.Defs
import Cartan.Lib.PhysicalDistanceMassForms

namespace Cartan.Spec

/-- A signed height restricts to a continuous closed-chamber height of class C² in the interior and vanishes on the signed seam. Its height, radial derivative, and angular derivative divided by sin beta are bounded. -/
def cartan_signed_section_jet_seam_bounds : Prop :=
  ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → ∀ height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center, (∀ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta 0 = 0) ∧ ContinuousOn (fun point : ℝ × ℝ => Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val point.1 point.2) (Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (0 : ℝ) (Real.pi / 6)) ∧ ContDiffOn ℝ 2 (fun point : ℝ × ℝ => Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val point.1 point.2) Cartan.PhysicalChamberForms.chamber ∧ ∃ bound : ℝ, 0 ≤ bound ∧ ∀ beta label, Cartan.interior beta label → |Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta label| ≤ bound ∧ |Cartan.PhysicalDistanceMassForms.sectionJet dim center height.val beta label 0| ≤ bound ∧ |Cartan.PhysicalDistanceMassForms.sectionJet dim center height.val beta label 1| ≤ bound * Real.sin beta

end Cartan.Spec
