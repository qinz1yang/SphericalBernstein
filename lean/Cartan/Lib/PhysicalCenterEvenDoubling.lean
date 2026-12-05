import Cartan.Lib.PhysicalCenterProjectedLoad
import Cartan.Lib.PhysicalSourceChamberHalves
import Cartan.Lib.AnalyticSphereNullImages

noncomputable section

open Set MeasureTheory Manifold Filter
open scoped Manifold Topology ENNReal

namespace Cartan.PhysicalCenterEvenDoubling

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalCenterHausdorffEnergy PhysicalSourceChamberHalves

theorem integral_double {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (positive : 0 < dim) (tube : PhysicalSignedTube.SignedTube dim center normal) {field : Height dim}
    (regular : ContinuousOn field (centerSet dim center))
    (even : ∀ point ∈ centerSet dim center, field (reflection dim point) = field point) :
    centerIntegral dim center field = 2 * ∫ point in Round.inSpace (FoldedEndpointOrbits.positiveSamples dim (physicalPoint center)),
      field point ∂μH[(dim : ℝ) + 4] := by
  obtain ⟨base, embedded, covers, samples, _⟩ := tube.parametrization
  let plot := fun point : Sphere (dim + 4) => (base point).val
  let part := fun back => plot '' half dim back
  let measure := (μH[(dim : ℝ) + 4] : Measure (Vec (dim + 6)))
  have full : range plot = centerSet dim center := by
    change range (Subtype.val ∘ base) = Subtype.val '' PhysicalSignedTube.surface dim center
    rw [range_comp, covers]
  have smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 1 plot :=
    (contMDiff_coe_sphere (n := dim + 5)).comp (embedded.contMDiff.of_le (by decide))
  have inj : Function.Injective plot := Subtype.val_injective.comp embedded.isEmbedding.injective
  have measurable (back : Bool) : MeasurableSet (part back) :=
    (smooth.continuous.isClosedEmbedding inj).measurableEmbedding.measurableSet_image.mpr (half_open dim back).measurableSet
  have subset (back : Bool) : part back ⊆ centerSet dim center := full ▸ image_subset_range ..
  have disjoint : Disjoint (part false) (part true) := (half_disjoint dim).image inj.injOn (subset_univ _) (subset_univ _)
  have imageHalf (back : Bool) : part back = Round.inSpace (orbitHalf dim (physicalPoint center) back) := by
    change (Subtype.val ∘ base) '' half dim back = Subtype.val '' _
    rw [image_comp, image_half positive samples]
  have mirror : reflection dim '' part false = part true := by
    rw [imageHalf, imageHalf, ← reflected_half]
    simp only [Round.inSpace, image_image]; rfl
  let faces := {point : Sphere (dim + 4) | faceEquation dim point.val = 0}
  obtain ⟨witness, off⟩ := exists_off_faces positive
  have negligible : measure (plot '' faces) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using AnalyticSphereNullImages.sphere_zero_image
      (dim := dim + 4) (by omega) (faceEquation_analytic dim) (witness := witness) off smooth
  have cover : centerSet dim center =ᵐ[measure] part false ∪ part true := by
    filter_upwards [show ∀ᵐ point ∂measure, point ∉ plot '' faces from compl_mem_ae_iff.mpr negligible] with point outside
    apply propext
    constructor
    · intro member
      obtain ⟨source, rfl⟩ := full.symm ▸ member
      by_cases front : source ∈ half dim false
      · exact Or.inl ⟨source, front, rfl⟩
      by_cases back : source ∈ half dim true
      · exact Or.inr ⟨source, back, rfl⟩
      exact (outside ⟨source, face_of_neither front back, rfl⟩).elim
    · exact fun member => union_subset (subset false) (subset true) member
  have compact := SchauderShortGraphMass.center_compact tube
  have finite := PhysicalCenterProjectedLoad.center_finite tube
  have integrable : IntegrableOn field (centerSet dim center) measure := by
    let : IsFiniteMeasure (measure.restrict (centerSet dim center)) := ⟨by simpa using finite⟩
    have on := regular.integrableOn_compact compact (μ := measure.restrict (centerSet dim center))
    simpa only [IntegrableOn, Measure.restrict_restrict compact.measurableSet, inter_self] using on
  have same : (∫ point in part true, field point ∂measure) = ∫ point in part false, field point ∂measure := by
    rw [← mirror]
    let iso := (reflection dim).toIsometryEquiv
    change (∫ point in iso '' part false, field point ∂μH[(dim : ℝ) + 4]) = _
    rw [(iso.measurePreserving_hausdorffMeasure ((dim : ℝ) + 4)).setIntegral_image_emb
      iso.toHomeomorph.measurableEmbedding field (part false)]
    exact setIntegral_congr_fun (measurable false) fun point member => even point (subset false member)
  change (∫ point in centerSet dim center, field point ∂measure) = _
  rw [setIntegral_congr_set cover, setIntegral_union disjoint (measurable true)
    (integrable.mono_set (subset false)) (integrable.mono_set (subset true)), same, ← two_mul, imageHalf]
  rfl

end Cartan.PhysicalCenterEvenDoubling
