import Cartan.Lib.AnalyticSphereNullImages
import Cartan.Lib.PhysicalEquatorSampleIsometry
import Cartan.Lib.PhysicalSourceChamberHalves

noncomputable section

open Set MeasureTheory Manifold Metric
open scoped Manifold MeasureTheory Matrix.Norms.Frobenius

namespace Cartan.RoundReferenceOrbitHalfMass

open PhysicalEquatorSampleIsometry PhysicalSourceChamberHalves FoldedEndpointOrbits

theorem positive_image {dim : ℕ} (positive : 0 < dim) :
    sphereMap dim '' half dim false = positiveSamples dim
      (Function.curry PhysicalChamberOrbitChords.reference) := by
  apply image_half positive (base := sphereMap dim) (back := false)
  intro beta _ label _ rotation axis _ foot sourceEq
  change horizontal dim foot.val = _
  rw [sourceEq, horizontal_sample]
  rfl

private theorem determinant_neg (dim : ℕ) (point : Vec (dim + 5)) :
    determinant dim (-point) = -determinant dim point := by
  simp [determinant, FoldedMatrixCovariants.cubic, Matrix.det_neg]
  ring

theorem neg_mem_half {dim : ℕ} (point : Sphere (dim + 4)) :
    -point ∈ half dim true ↔ point ∈ half dim false := by
  change (regularFactor dim (-point.val) ≠ 0 ∧ 0 < -determinant dim (-point.val)) ↔ _
  simp [regularFactor, determinant_neg, half, orient]

theorem half_mass_eq (dim : ℕ) :
    μH[(dim : ℝ) + 4] (half dim true) = μH[(dim : ℝ) + 4] (half dim false) := by
  let antipodal := fun point : Sphere (dim + 4) => -point
  have iso : Isometry antipodal := fun first second => isometry_neg first.val second.val
  have image : antipodal '' half dim false = half dim true := by
    ext point
    constructor
    · rintro ⟨source, member, rfl⟩
      exact (neg_mem_half source).mpr member
    · intro member
      exact ⟨-point, (neg_mem_half (-point)).mp (by simpa using member), neg_neg point⟩
  rw [← image, iso.hausdorffMeasure_image (Or.inl (by positivity))]

theorem faces_null {dim : ℕ} (positive : 0 < dim) :
    μH[(dim : ℝ) + 4] (half dim false ∪ half dim true)ᶜ = 0 := by
  obtain ⟨witness, offFaces⟩ := exists_off_faces positive
  have null := AnalyticSphereNullImages.sphere_zero_image (dim := dim + 4) (by omega)
    (faceEquation_analytic dim) (witness := witness) offFaces
    (plot := fun point => point.val) contMDiff_coe_sphere
  rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity))] at null
  apply measure_mono_null _ (by simpa only [Nat.cast_add, Nat.cast_ofNat] using null)
  exact fun point absent => face_of_neither (fun hit => absent (Or.inl hit))
    (fun hit => absent (Or.inr hit))

theorem twice_positive_mass {dim : ℕ} (positive : 0 < dim) :
    2 * area (positiveSamples dim (Function.curry PhysicalChamberOrbitChords.reference)) =
      (μH[(dim : ℝ) + 4] : Measure (Sphere (dim + 4))) univ := by
  have measurable := (half_open dim false).measurableSet.union (half_open dim true).measurableSet
  have total := measure_add_measure_compl (μ := (μH[(dim : ℝ) + 4] : Measure (Sphere (dim + 4)))) measurable
  rw [faces_null positive, add_zero, measure_union (half_disjoint dim) (half_open dim true).measurableSet,
    half_mass_eq] at total
  rw [← positive_image positive, area, (sphereMap_isometry dim).hausdorffMeasure_image (Or.inl (by positivity)),
    two_mul]
  exact total

end Cartan.RoundReferenceOrbitHalfMass
