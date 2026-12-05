import Cartan.Spec.round_meridian_positive_half_mass
import Cartan.Lib.RoundReferenceOrbitHalfMass
import Cartan.Lib.UnitSphereInversionArea
import Cartan.Lib.EvenSphereRadialCalibration

open Set MeasureTheory
open scoped MeasureTheory ENNReal

namespace Cartan.Proof

theorem round_meridian_positive_half_mass : Cartan.Spec.round_meridian_positive_half_mass := by
  intro dim allowed
  let mass := area (FoldedEndpointOrbits.positiveSamples dim (Function.curry PhysicalChamberOrbitChords.reference))
  have positive : 0 < dim := by omega
  have raw : 2 * mass.toReal = ((μH[(dim : ℝ) + 4] : Measure (Sphere (dim + 4))) univ).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
      congrArg ENNReal.toReal (RoundReferenceOrbitHalfMass.twice_positive_mass positive)
  have sphereArea := UnitSphereInversionArea.mass_eq_radial_integral (dim := dim + 4) (by omega)
  rw [Nat.cast_add, Nat.cast_ofNat] at sphereArea
  have nonzero : (PatchHausdorffArea.normalization (dim + 4) : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (PatchHausdorffArea.normalization_pos _)).ne'
  calc
    _ = (2 * mass.toReal) / (PatchHausdorffArea.normalization (dim + 4) : ℝ) := by
      change 2 / (PatchHausdorffArea.normalization (dim + 4) : ℝ) * mass.toReal = _
      ring
    _ = ∫ point : Vec (dim + 4), (2 / (1 + ‖point‖ ^ 2)) ^ (dim + 4) := by
      rw [raw, sphereArea]; field_simp
    _ = _ := by
      rcases allowed with rfl | rfl
      · exact EvenSphereRadialCalibration.integral_eight
      · exact EvenSphereRadialCalibration.integral_ten

end Cartan.Proof
