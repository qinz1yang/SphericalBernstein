import Cartan.Spec.physical_slab_graph_principal_faces
import Cartan.Lib.AnalyticSphereNullImages
import Cartan.Lib.PhysicalSlabPrincipalOrbitImage
import Cartan.Lib.PhysicalSourceOpenHalvesDense

open Set MeasureTheory Manifold
open scoped Manifold MeasureTheory

namespace Cartan.Proof

open PhysicalSignedTube PhysicalChordGauge PhysicalGraphChamberProfile
open PhysicalSourceChamberHalves SignedTubeGraphImageMass

theorem physical_slab_graph_principal_faces : Cartan.Spec.physical_slab_graph_principal_faces := by
  intro dim center normal height allowed tube signed _short
  have positive : 0 < dim := by omega
  haveI : NeZero dim := ⟨positive.ne'⟩
  obtain ⟨base, embedded, covers, samples, normalSmooth, _⟩ := tube.parametrization
  let plot := displacement normal height ∘ base
  let sites := half dim false ∪ half dim true
  have smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 1 plot :=
    plot_smooth embedded normalSmooth signed
  have graph_eq : graphSet dim center normal height = range plot := by
    rw [graphSet, PhysicalShortGraphSymmetry.graph_vectors tube]
    ext target
    constructor
    · rintro ⟨_, ⟨point, member, rfl⟩, rfl⟩
      rw [← covers] at member
      obtain ⟨source, rfl⟩ := member
      exact ⟨source, rfl⟩
    · rintro ⟨source, rfl⟩
      exact ⟨_, ⟨base source, covers ▸ mem_range_self source, rfl⟩, rfl⟩
  dsimp only
  rw [graph_eq, PhysicalSlabPrincipalOrbitImage.principal_image tube signed covers samples]
  change closure (plot '' sites) = range plot ∧
    areaMeasure (halfDim dim) (range plot) (range plot ∩ (plot '' sites)ᶜ) = 0
  constructor
  · exact (closure_minimal (image_subset_range ..) (isCompact_range smooth.continuous).isClosed).antisymm
      (smooth.continuous.range_subset_closure_image_dense (PhysicalSourceOpenHalvesDense.dense_halves positive))
  · let faces := {source : Sphere (dim + 4) | faceEquation dim source.val = 0}
    obtain ⟨witness, offFaces⟩ := exists_off_faces positive
    have negligible : μH[((dim + 4 : ℕ) : ℝ)] (plot '' faces) = 0 :=
      AnalyticSphereNullImages.sphere_zero_image (dim := dim + 4) (by omega)
        (faceEquation_analytic dim) (witness := witness) offFaces smooth
    have contained : range plot ∩ (plot '' sites)ᶜ ⊆ plot '' faces := by
      rintro _ ⟨⟨source, rfl⟩, missing⟩
      exact ⟨source, face_of_neither (fun hit => missing ⟨source, Or.inl hit, rfl⟩)
        (fun hit => missing ⟨source, Or.inr hit, rfl⟩), rfl⟩
    have null := measure_mono_null contained negligible
    have dimension : 2 * halfDim dim = dim + 4 := by rcases allowed with rfl | rfl <;> decide
    rw [areaMeasure, dimension, Measure.smul_apply,
      (Measure.restrict_le_self (s := range plot)).absolutelyContinuous null, smul_zero]

end Cartan.Proof
