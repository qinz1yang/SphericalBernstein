import Cartan.Spec.physical_short_graph_reflection_doubling
import Cartan.Lib.AnalyticSphereNullImages
import Cartan.Lib.PhysicalSourceChamberHalves
import Cartan.Lib.SignedTubeGraphImageMass

noncomputable section

open Set MeasureTheory Manifold
open scoped Manifold MeasureTheory

namespace Cartan.Proof

open PhysicalSourceChamberHalves SignedTubeGraphImageMass

theorem physical_short_graph_reflection_doubling : Cartan.Spec.physical_short_graph_reflection_doubling := by
  intro dim center normal allowed tube height signed short
  have positive : 0 < dim := by omega
  obtain ⟨base, embedded, covers, samples, normalSmooth, tubeInj, _⟩ := tube.parametrization
  let plot := displacement normal height ∘ base
  let part := fun back => plot '' half dim back
  let mass := (μH[(dim : ℝ) + 4] : Measure (Vec (dim + 6)))
  have smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 1 plot :=
    plot_smooth embedded normalSmooth signed
  have injective : Function.Injective plot := plot_injective covers tubeInj short
  have measurable (back : Bool) : MeasurableSet (part back) :=
    (smooth.continuous.isClosedEmbedding injective).measurableEmbedding.measurableSet_image.mpr
      (half_open dim back).measurableSet
  have disjoint : Disjoint (part false) (part true) :=
    (half_disjoint dim).image injective.injOn (subset_univ _) (subset_univ _)
  have front := image_half positive samples false
  have exchange : sigma '' (base '' half dim false) = base '' half dim true := by
    rw [front, image_half positive samples true, reflected_half]
  have mirror : reflection dim '' part false = part true := by
    change reflection dim '' ((displacement normal height ∘ base) '' half dim false) =
      (displacement normal height ∘ base) '' half dim true
    rw [image_comp, image_comp, ← exchange]
    simp only [image_image]
    apply image_congr
    intro source _
    exact displacement_reflected tube signed (covers ▸ mem_range_self source)
  have same : mass (part true) = mass (part false) := by
    rw [← mirror]
    exact (reflection dim).isometry.hausdorffMeasure_image (Or.inl (by positivity)) _
  let faces := {point : Sphere (dim + 4) | faceEquation dim point.val = 0}
  obtain ⟨witness, offFaces⟩ := exists_off_faces positive
  have negligible : mass (plot '' faces) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using AnalyticSphereNullImages.sphere_zero_image
      (dim := dim + 4) (by omega) (faceEquation_analytic dim) (witness := witness) offFaces smooth
  have total : mass (range plot) = mass (part false ∪ part true) := by
    apply le_antisymm
    · calc
        mass (range plot) ≤ mass ((part false ∪ part true) ∪ plot '' faces) := by
          apply measure_mono
          rintro _ ⟨point, rfl⟩
          by_cases frontMem : point ∈ half dim false
          · exact Or.inl (Or.inl ⟨point, frontMem, rfl⟩)
          by_cases backMem : point ∈ half dim true
          · exact Or.inl (Or.inr ⟨point, backMem, rfl⟩)
          exact Or.inr ⟨point, face_of_neither frontMem backMem, rfl⟩
        _ ≤ mass (part false ∪ part true) + mass (plot '' faces) := measure_union_le _ _
        _ = _ := by rw [negligible, add_zero]
    · exact measure_mono (union_subset (image_subset_range ..) (image_subset_range ..))
  have totalArea := graph_image_area (height := height) tube covers (univ : Set (Sphere (dim + 4)))
  rw [image_univ, covers, image_univ] at totalArea
  have frontArea := graph_image_area (height := height) tube covers (half dim false)
  rw [front] at frontArea
  change area (Round.graph (FoldedEndpointOrbits.positiveSamples dim (physicalPoint center)) normal height) =
    mass (part false) at frontArea
  change area (Round.graph _ normal height) = mass (range plot) at totalArea
  rw [totalArea, frontArea, total, measure_union disjoint (measurable true), same, two_mul]

end Cartan.Proof
