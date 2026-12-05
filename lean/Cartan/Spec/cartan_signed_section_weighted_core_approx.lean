import Cartan.Defs
import Cartan.Spec.cartan_signed_section_jet_seam_bounds

namespace Cartan.Spec

/-- Given the section bounds and seam vanishing, every signed height can be approximated by smooth chamber tests in the reference weighted first-order squared norm. -/
def cartan_signed_section_weighted_core_approx : Prop :=
  Cartan.Spec.cartan_signed_section_jet_seam_bounds → ∀ (dim : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), (dim = 4 ∨ dim = 6) → Cartan.PhysicalSignedTube.SignedTube dim center normal → ∀ (height : Cartan.PhysicalDistanceMassForms.SignedHeight dim center) (tol : ℝ), 0 < tol → ∃ test : Cartan.PhysicalChamberForms.tests, let error : Cartan.Field ℝ := fun beta label => Cartan.PhysicalDistanceHomotopy.sectionHeight dim center height.val beta label - test.val (beta, label); Cartan.chamberIntegral (fun beta label => Cartan.PhysicalChamberForms.sourceDensity dim beta label * (error beta label ^ 2 + Cartan.derivAxis 0 error beta label ^ 2 + (Cartan.derivAxis 1 error beta label / Real.sin beta) ^ 2)) < tol

end Cartan.Spec
