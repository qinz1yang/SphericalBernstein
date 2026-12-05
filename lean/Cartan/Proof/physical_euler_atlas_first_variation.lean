import Cartan.Spec.physical_euler_atlas_first_variation
import Cartan.Lib.PhysicalEulerCenterIntegration
import Cartan.Lib.PhysicalTraceChamberMass
import Cartan.Proof.physical_euler_atlas_signed_character

noncomputable section

open MeasureTheory

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalEulerAtlas PhysicalSchauderVariation
open PhysicalChamberForms PhysicalEulerOrbitCalibration

theorem physical_euler_atlas_first_variation : Cartan.Spec.physical_euler_atlas_first_variation := by
  intro dim center normal dimension tube bounds atlas time height value signed short agrees test testSigned
  let _ : NeZero dim := ⟨by omega⟩
  let current := field atlas normal time height
  let weight := fun point => current point * test point
  have character := physical_euler_atlas_signed_character dim center normal dimension tube atlas time height signed short
  have continuous := EulerAtlasCarrierPairing.field_continuous tube atlas time signed.regular short
  have raw := PhysicalEulerCenterIntegration.invariant_center_integral dimension tube bounds
    (weight := weight) (continuous.mul testSigned.regular.continuous)
    (fun rotation orthogonal point inside => by
      simp only [weight, current, character.1 rotation orthogonal point inside, testSigned.rotated rotation orthogonal point inside])
    (fun point inside => by simp only [weight, current, character.2 point inside, testSigned.reflected point inside, neg_mul_neg])
  have pairing := EulerAtlasCarrierPairing.field_pairing tube atlas time signed.regular short test testSigned.regular
  let twice := 2 * MeridianAngularMass.factor dim
  have nonzero : twice ≠ 0 := (mul_pos (by norm_num : (0:ℝ) < 2) (MeridianAngularMass.factor_pos dim (by omega))).ne'
  have measured : massPair dim center current test = (calibration dim / twice) *
      ((PatchHausdorffArea.normalization (dim+4) : ℝ) * (fullFirstArea dim center normal height test -
        (1 - time) * fullFirstArea dim center normal 0 test)) := by
    rw [← pairing, div_mul_eq_mul_div, eq_div_iff nonzero]
    change massPair dim center current test * twice = calibration dim * (∫ point, weight point ∂EulerAtlasCarrierPairing.mass dim center)
    rw [raw]
    simp only [massPair, sectionHeight, weight, mul_assoc, twice]
    ring
  have zeroSigned : SignedC2 dim center 0 := ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ => neg_zero.symm⟩
  have zeroShort : inTube dim center 0 := fun _ _ => by norm_num
  convert graphArea_line_derivative tube bounds signed.regular short testSigned.regular using 1
  rw [PhysicalTraceChamberMass.mass_congr_left tube agrees test, measured,
    area_rate dimension tube bounds zeroSigned zeroShort testSigned, area_rate dimension tube bounds signed short testSigned]
  unfold areaScale twice
  ring

end Cartan.Proof
