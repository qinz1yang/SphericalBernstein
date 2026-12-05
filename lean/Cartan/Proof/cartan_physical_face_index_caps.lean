import Cartan.Spec.cartan_physical_face_index_caps
import Cartan.Lib.PhysicalFaceSchurBound

noncomputable section

namespace Cartan.Proof

open PhysicalChamberForms PhysicalFaceCoordinates PhysicalSharedFaceMeans

private theorem physical_index_cap {dim : ℕ} {center : PhysicalCenter} {alpha shift : ℝ}
    (dim_pos : 0 < dim) (regular : ChamberBounds dim center)
    (certificate : lowerFaces (.physical dim) (physicalCellForm dim center alpha shift)) :
    Spectral.IndexAtMost (form dim center alpha shift) 2 := by
  obtain ⟨bounds, localChecks, inertia⟩ := certificate
  apply CertifiedFaceInertia.indexAtMost_of_cell_minorants (faceMeans dim) (cellEnergy center alpha shift)
    (count := 2) (certificate := inertia)
  · intro cell test
    exact PhysicalFaceSchurBound.cell_minorant dim_pos regular cell (bounds cell)
      (localChecks cell).1 (localChecks cell).2 test
  · exact fun test => (sum_cell_energy regular alpha shift test).le

theorem cartan_physical_face_index_caps : Cartan.Spec.cartan_physical_face_index_caps := by
  intro dim center small regular lower
  have dim_pos : 0 < dim := by rcases small with rfl | rfl <;> decide
  exact ⟨physical_index_cap dim_pos regular lower.1, physical_index_cap dim_pos regular lower.2⟩

end Cartan.Proof
