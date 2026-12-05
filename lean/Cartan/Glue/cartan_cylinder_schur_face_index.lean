import Cartan.Spec.cartan_cylinder_schur_face_index
import Cartan.Spec.cartan_cylinder_adjusted_cell_coefficients
import Cartan.Spec.cartan_cylinder_cell_dual_variance
import Cartan.Spec.cartan_cell_centered_energy_minorant
import Cartan.Spec.cartan_cell_schur_shape_minorant
import Cartan.Spec.cartan_cylinder_shared_trace_moments
import Cartan.Spec.cartan_assembled_face_index_pullback

namespace Cartan.Glue

theorem cartan_cylinder_schur_face_index :
    Cartan.Spec.cartan_cylinder_adjusted_cell_coefficients →
    Cartan.Spec.cartan_cylinder_cell_dual_variance →
    Cartan.Spec.cartan_cell_centered_energy_minorant →
    Cartan.Spec.cartan_cell_schur_shape_minorant →
    Cartan.Spec.cartan_cylinder_shared_trace_moments →
    Cartan.Spec.cartan_assembled_face_index_pullback →
    Cartan.Spec.cartan_cylinder_schur_face_index := by
  intro regularity variance centered schur shared pullback moving param ref upper flux
    paramNonneg refNonneg control faces
  let fields := cylinderCellForm moving param ref upper (-1/256) flux true
  obtain ⟨bounds, checks, inertia⟩ := faces
  let blocks := fun cell : Cell .cylinder => (localSchur (bounds cell) cell (fields cell)).2
  obtain ⟨traces, traceData⟩ := shared param ref upper paramNonneg refNonneg
  apply pullback .cylinder Folded.chamberTests blocks traces _ 2 (by decide) inertia
  intro test
  unfold MovingWindowForms.adjustedValue
  apply Finset.sum_le_sum
  intro cell _
  let height := MovingWindowForms.cellHeight param ref upper cell test
  have regular := regularity moving param ref upper flux paramNonneg refNonneg control cell
  obtain ⟨valid, pivot⟩ := checks cell
  obtain ⟨smooth, moments⟩ := traceData test cell
  rw [← moments]
  exact (schur .cylinder cell (fields cell) (bounds cell) height regular valid pivot smooth).trans
    (centered .cylinder cell (fields cell) (bounds cell) height regular valid smooth
      (variance cell (fields cell) (bounds cell) height regular valid smooth))

end Cartan.Glue
