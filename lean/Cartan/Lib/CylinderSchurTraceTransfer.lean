import Cartan.Lib.CylinderShapeMoments
import Cartan.Spec.cartan_cylinder_shared_trace_moments
import Cartan.Spec.cartan_assembled_face_index_pullback

noncomputable section

open scoped ContDiff

namespace Cartan.CylinderSchurTraceTransfer

open CylinderGridFaceMeans SharedFaceMatrixComparison CellSchurMoments

theorem shared : Spec.cartan_cylinder_shared_trace_moments := by
  intro param ref upper hp hr
  refine ⟨trace hp hr upper, fun test cell => ?_⟩
  have smooth := (cellHeight_smooth hp hr upper cell test).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  refine ⟨smooth, ?_⟩
  change _ = restrictFaces cell _
  rw [trace_restriction]
  funext face
  have moment := CylinderShapeMoments.shape_moment cell smooth face
  by_cases present : cell.present face
  · simp only [shapeMoments, present, ↓reduceIte] at moment ⊢
    linarith
  · have zero : cellMeans cell (MovingWindowForms.cellHeight param ref upper cell test) face = 0 := by
      rw [← trace_restriction hp hr]
      exact restrictFaces_of_none (by simp [Cell.faceId, present]) _
    simp [shapeMoments, present, zero]

theorem pullback : Spec.cartan_assembled_face_index_pullback := by
  intro mesh space _ _ blocks traces value count small cert minorant
  apply indexAtMost_of_linear_lower traces (lower := Spectral.matrixValue (assembledFaces blocks))
  · simp [Spectral.matrixValue]
  · intro test
    rw [assembled_value]
    exact minorant test
  · rcases small.lt_or_eq with strict | rfl
    · exact indexAtMost_lowerInertia _ strict cert
    · obtain ⟨basis, det, bound⟩ := cert
      have result := (Proof.spectral_inertia_of_diagonal_minorant _ _ basis _ det bound).1
      simpa only [Fin.is_lt, ↓reduceIte, neg_lt_zero, zero_lt_one, Finset.filter_true,
        Finset.card_univ, Fintype.card_fin] using result

end Cartan.CylinderSchurTraceTransfer
