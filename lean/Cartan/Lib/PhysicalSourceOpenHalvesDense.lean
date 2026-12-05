import Cartan.Lib.PhysicalSourceChamberHalves
import Cartan.Lib.FoldedShapeSphereClosure
import Cartan.Proof.cartan_folded_base_source_coverage

open Set

namespace Cartan.PhysicalSourceOpenHalvesDense

open PhysicalSourceChamberHalves FoldedShapeSphereClosure FoldedGraphPresentation

theorem dense_halves {dim : ℕ} (positive : 0 < dim) : Dense (half dim false ∪ half dim true) := by
  apply (dense_samples Proof.cartan_folded_base_source_coverage positive).mono
  rintro _ ⟨rotation, axis, unit, site, regular, rfl⟩
  have ordered : site.2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) := by
    rcases regular.2 with negative | pos
    · exact ⟨negative.1.le, by linarith [negative.2, Real.pi_pos]⟩
    · exact ⟨by linarith [pos.1, Real.pi_pos], pos.2.le⟩
  let rep : Presentation dim := ⟨site.1, Ioo_subset_Icc_self regular.1, site.2, ordered, axis, unit, rotation⟩
  have present : Presents rep (footAt rotation axis unit site) :=
    (PhysicalGraphSampling.presents_iff_sample ..).mpr rfl
  rcases regular.2 with negative | pos
  · exact Or.inr ((half_iff present true).mpr
      (show interior site.1 (-site.2) from ⟨regular.1, neg_pos.mpr negative.2, by linarith [negative.1]⟩))
  · exact Or.inl ((half_iff present false).mpr ⟨regular.1, pos⟩)

end Cartan.PhysicalSourceOpenHalvesDense
