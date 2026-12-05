import Cartan.Lib.PhysicalCenterHausdorffEnergy
import Cartan.Lib.PhysicalSignedChamberGram
import Cartan.Lib.PhysicalAreaVariationData

noncomputable section

namespace Cartan.ChamberTangentialEnergyAssembly

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceMassForms PhysicalHessianEnergyCore
open PhysicalSignedChamberGram PhysicalTrialQuadrature PhysicalSignedMassPairing

theorem energy_of_section_square {dim : ℕ} [NeZero dim] (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (test : Test dim center) (field : Height dim)
    (equal : ∀ beta label, interior beta label → sectionHeight dim center field beta label =
      sectionHeight dim center test.val beta label ^ 2 + quadratic (geometry dim center beta label).metric⁻¹
        (sectionJet dim center test.val beta label)) :
    energySq test = weightedIntegral dim center (sectionHeight dim center field) := by
  have value := signed_integral dim_ge tube bounds 0 (-1) test
  have he : energySq test = signedValue dim center 0 (-1) test := by
    unfold energySq signedValue PhysicalDistanceSchauder.massPair massPair weightedIntegral
    simp only [zero_mul, sub_zero, neg_one_mul, sub_neg_eq_add]
    simp only [mul_assoc]
  rw [he, value, integral_eq (signed_integrable dim_ge tube bounds 0 (-1) test test)]
  apply congrArg (calibration dim * ·)
  apply PhysicalAreaVariationData.chamberIntegral_congr
  intro beta label inside
  change (geometry dim center beta label).density *
    (quadratic _ (sectionJet dim center test.val beta label) - (0 * _ + -1) *
      sectionHeight dim center test.val beta label * sectionHeight dim center test.val beta label) = _
  rw [equal beta label inside]
  ring

end Cartan.ChamberTangentialEnergyAssembly
