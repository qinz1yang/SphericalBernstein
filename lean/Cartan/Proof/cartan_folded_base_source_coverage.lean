import Cartan.Spec.cartan_folded_base_source_coverage
import Cartan.Lib.FoldedGraphPresentation

open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

theorem cartan_folded_base_source_coverage : Cartan.Spec.cartan_folded_base_source_coverage := by
  intro dim positive foot
  obtain ⟨rep, axial, matrix⟩ := FoldedGraphPresentation.exists_presentation positive foot
  refine ⟨rep.beta, rep.beta_mem, rep.label, rep.label_mem, rep.rotation, rep.axis, rep.axis_unit, ?_⟩
  apply (split dim 5).injective
  rw [PhysicalSignedTube.sourceSample, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact axial
  · apply frame.injective
    change FoldedOrbitLift.matrixPart foot = frame (frame.symm _)
    rw [frame.apply_symm_apply, FoldedGraphDiagonal.source_matrix]
    exact matrix

end Cartan.Proof
