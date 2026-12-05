import Cartan.Lib.PhysicalHessianCalibratedProbe
import Cartan.Lib.PhysicalCenterLiftedLoad
import Cartan.Spec.short_signed_area_variation_calibration
import Cartan.Spec.physical_distance_hessian_local_weak_coefficients

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.PhysicalHessianOrbitCalibration

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHessianEnergyCore PhysicalCenterHausdorffEnergy
open PhysicalPolarTestAverage PhysicalSchauderAtlas PhysicalSchauderVariation PhysicalHessianBallDensities

def EvenChamberCalibration (dim : ℕ) (center : PhysicalCenter) : Prop :=
  ∃ scale : ℝ, 0 < scale ∧ ∀ field : Height dim, ContinuousOn field (centerSet dim center) →
    (∀ rotation orthogonal point, point ∈ centerSet dim center → field (act rotation orthogonal point) = field point) →
    (∀ point ∈ centerSet dim center, field (reflection dim point) = field point) →
    PhysicalDistanceMassForms.weightedIntegral dim center (sectionHeight dim center field) =
      scale * centerIntegral dim center field

theorem local_weak_coefficients_of_calibrations (areaLaw : Spec.short_signed_area_variation_calibration)
    (massLaw : ∀ (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)),
      (dim = 4 ∨ dim = 6) → PhysicalSignedTube.SignedTube dim center normal → PhysicalChamberForms.ChamberBounds dim center →
      EvenChamberCalibration dim center) : Spec.physical_distance_hessian_local_weak_coefficients := by
  intro dim center normal dims tube bounds height shift form atlas signed gate trace shifted
  obtain ⟨factor, positive, area⟩ := areaLaw dim center normal dims tube bounds
  obtain ⟨scale, _, mass⟩ := massLaw dim center normal dims tube bounds
  let normalization : ℝ := PatchHausdorffArea.normalization (dim + 4)
  apply PhysicalHessianCalibratedProbe.localizes_of_calibration tube atlas signed gate trace shifted positive
    (massFactor := scale * normalization) (fun graph sg short test => area graph sg short test.val test.property)
  intro index probe probeData extension extReg liftProbe field fieldReg fieldSigned
  let patch := atlas.patch index
  let product := fun point => field point * projected extension point
  have projectedData := projected_signed center extReg
  have cal : PhysicalDistanceMassForms.weightedIntegral dim center (sectionHeight dim center product) =
      scale * centerIntegral dim center product := by
    apply mass product (fieldReg.mul projectedData.regular.continuous.continuousOn)
    · intro rotation orthogonal point member
      simp only [product, fieldSigned.1 rotation orthogonal point member, projectedData.rotated rotation orthogonal point member]
    · intro point member
      simp only [product, fieldSigned.2 point member, projectedData.reflected point member, neg_mul_neg]
  have massEq : massPair dim center field (projected extension) = scale * centerIntegral dim center product := by
    convert cal using 1
    unfold massPair PhysicalDistanceMassForms.weightedIntegral sectionHeight product
    simp only [mul_assoc]
  have projection := PhysicalCenterProjectedLoad.center_projection tube fieldReg fieldSigned extReg
  have localMass := PhysicalCenterLiftedLoad.center_lifted_load tube patch probeData.2.1 probeData.2.2 fieldReg extReg.continuous liftProbe
  rw [massEq, show centerIntegral dim center product = _ from projection, localMass]
  let weight := volumeDensity (density patch.chart normal)
  change scale * (normalization * (∫ point in ball (dim + 4) 2, (weight point * field (patch.chart point)) * probe point)) =
    ∫ point in ball (dim + 4) 2, ((scale * normalization * weight point) * field (patch.chart point)) * probe point
  rw [← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro point _
  ring

end Cartan.PhysicalHessianOrbitCalibration
