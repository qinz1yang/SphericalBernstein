import Cartan.Spec.physical_bochner_parallel_hessian
import Cartan.Lib.PhysicalBochnerChamberSpectrum
import Cartan.Lib.PhysicalBochnerLeafFrame
import Cartan.Lib.PhysicalSourceOpenHalvesDense

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open PhysicalBochnerChamberSpectrum PhysicalBochnerPrincipalData PhysicalBochnerSurfaceTrace
open PhysicalBochnerOrbitVelocities PhysicalDistanceBochnerForms PhysicalSourceChamberHalves
open PhysicalSectionRealization PhysicalSignedTube

theorem physical_bochner_parallel_hessian : Cartan.Spec.physical_bochner_parallel_hessian := by
  intro dim center normal distance row tube bounds coord
  have positive : 0 < dim := by omega
  let : NeZero dim := ⟨positive.ne'⟩
  apply PhysicalBochnerLeafFrame.bounds_of_spectrum row tube coord
  have front (point : Sphere (dim + 5)) (onHalf : point ∈ orbitHalf dim (physicalPoint center) false) :
      HasSpectrum dim center distance point.val := by
    obtain ⟨beta, label, inside, vector, unit, rot, located⟩ := onHalf
    change interior beta label at inside
    let sample := physicalPoint center beta label
    have initial : HasSpectrum dim center distance (Folded.meridianPoint (sectionAxis dim) sample) := by
      rcases row with rfl | rfl
      · exact canonical (count := 3) (site := (beta, label)) (Or.inl rfl) tube bounds coord inside
      · exact canonical (count := 5) (site := (beta, label)) (Or.inr rfl) tube bounds coord inside
    obtain ⟨orthogonal, moved⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) vector
      ((sectionAxis_unit dim).trans unit.symm)
    have equal := FoldedOrbitSymmetries.act_meridian rot orthogonal (sectionAxis dim) sample
    rw [moved] at equal
    rw [located, ← equal]
    exact transport coord (Polar.actLinearIsometry rot orthogonal) (rotation_maps tube rot orthogonal)
      (sign := 1) (Or.inl rfl) (fun arg hm => by rw [one_smul]; exact tube.rotatedNormal rot orthogonal arg hm) initial
  have back (point : Sphere (dim + 5)) (onHalf : point ∈ orbitHalf dim (physicalPoint center) true) :
      HasSpectrum dim center distance point.val := by
    rw [← reflected_half] at onHalf
    obtain ⟨other, ho, rfl⟩ := onHalf
    have preserves : MapsTo (reflection dim) (centerSet dim center) (centerSet dim center) := by
      rintro _ ⟨base, hb, rfl⟩
      exact ⟨sigma base, tube.reflectedImage.subset ⟨base, hb, rfl⟩, rfl⟩
    exact transport coord (reflection dim).toLinearIsometry preserves (sign := -1) (Or.inr rfl)
      (fun arg hm => by simpa using tube.reflectedNormal arg hm) (front other ho)
  obtain ⟨base, embedded, covers, samples, _⟩ := tube.parametrization
  let raw (source : Sphere (dim + 4)) : centerSet dim center :=
    ⟨(base source).val, base source, covers ▸ mem_range_self source, rfl⟩
  have cont : Continuous raw := (continuous_subtype_val.comp embedded.contMDiff.continuous).subtype_mk _
  have closed := (closed_spectrum row tube coord).preimage cont
  have onSites : half dim false ∪ half dim true ⊆ {source | HasSpectrum dim center distance (raw source).val} := by
    rintro source (first | last)
    · exact front (base source) ((image_half positive samples false).subset ⟨source, first, rfl⟩)
    · exact back (base source) ((image_half positive samples true).subset ⟨source, last, rfl⟩)
  rintro _ ⟨target, member, rfl⟩
  obtain ⟨source, rfl⟩ := covers.symm ▸ member
  exact closure_minimal onSites closed (PhysicalSourceOpenHalvesDense.dense_halves positive source)

end Cartan.Proof
