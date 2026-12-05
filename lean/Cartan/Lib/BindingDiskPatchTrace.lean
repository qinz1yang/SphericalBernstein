import Cartan.Lib.BindingDiskPatchJets
import Cartan.Lib.RoundPatchTangentCoordinates

noncomputable section

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskPatchTrace

open Round BindingGateMatrixDisk BindingDiskGraphAlgebra BindingDiskCapCoordinates
open BindingDiskPatchJets SphericalPatchMeanPairings

theorem mean_up {dim : ℕ} {surface : FoldedGateImages.Surface dim} {radius slab : ℝ} {height : Vec 5 → ℝ}
    (graph : GraphOn surface radius slab height) (positive : 0 < slab) {matrix : Vec 5}
    (member : matrix ∈ ball 0 radius) (inside : 0 < radiusSq matrix (height matrix))
    (reg : ContDiffAt ℝ ∞ height matrix) (direction : Vec dim) {patch : Patch (dim + 4) (dim + 6)}
    (here : patch.At (inSpace (surface : Set _)) (cap direction matrix (height matrix))) :
    let slope := gradient height matrix
    let bend := fderiv ℝ (gradient height) matrix
    mean patch.chart patch.base (up direction matrix (height matrix) slope) =
      BindingDiskGraphAlgebra.graphTrace dim matrix (height matrix) slope bend := by
  let slope := gradient height matrix
  let bend := fderiv ℝ (gradient height) matrix
  let value := height matrix
  let point := cap direction matrix value
  let normal := up direction matrix value slope
  let frame := first patch.chart patch.base
  let gram := metric patch.chart patch.base
  let len := √(lengthSq matrix value slope)
  let pair := radialPair matrix value slope
  let tangent := tilt matrix value slope
  let form := (innerSL ℝ (E := Vec 5)).bilinearComp (bend.comp (matrixRead dim)) (matrixRead dim)
  have unit : ∀ coord ∈ inSpace (dim := dim + 4) (surface : Set _), ‖coord‖ = 1 := fun _ hit => RoundVar.norm_of_mem_inSpace hit
  have pos := lengthSq_pos inside slope
  have lenSq : len ^ 2 = lengthSq matrix value slope := Real.sq_sqrt pos.le
  have length : 0 < len := Real.sqrt_pos.mpr pos
  have hpos : ‖point‖ = 1 := unit _ (at_mem here)
  have sphereJets := sphere_jets unit here
  obtain ⟨atNormal, secondJet⟩ := patch_jets graph positive member inside reg direction here
  have hn : NormalAt patch normal := atNormal
  have orth : ⟪point, normal⟫_ℝ = 0 := by rw [← show patch.chart patch.base = point from here.1]; exact hn.2.1
  have gm : Matrix.gram ℝ frame = gram := by ext row col; rfl
  have contraction := gram_trace_eq' (m := dim + 4) (N := dim + 6) rfl frame
    (PatchCoordinates.frame_independent here) point normal hpos hn.1 orth sphereJets.1 hn.2.2 form
  rw [gm] at contraction
  have posForm : form point point = ⟪bend matrix, matrix⟫_ℝ := by
    change ⟪bend (matrixRead dim point), matrixRead dim point⟫_ℝ = _
    simp [point, cap_assemble]
  have normForm : form normal normal = ⟪bend tangent, tangent⟫_ℝ / lengthSq matrix value slope := by
    change ⟪bend (matrixRead dim normal), matrixRead dim normal⟫_ℝ = _
    simp only [normal, read_up, map_smul, real_inner_smul_left, real_inner_smul_right]
    change -len⁻¹ * (-len⁻¹ * ⟪bend tangent, tangent⟫_ℝ) = _
    rw [← lenSq]
    ring
  have ambientTrace : ∑ index : Fin (dim + 6), form (axis index) (axis index) =
      ∑ index : Fin 5, ⟪bend (axis index), axis index⟫_ℝ := read_axis_sum bend
  rw [ambientTrace, posForm, normForm] at contraction
  have invMetric : (∑ row, ∑ col, gram⁻¹ row col * gram col row) = ((dim + 4 : ℕ) : ℝ) := by
    change (gram⁻¹ * gram).trace = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (Angular.metric_det_pos here.derivative_injective).ne')]
    simp
  have entries (row col : Fin (dim + 4)) : secondForm patch.chart patch.base normal row col =
      len⁻¹ * (form (frame row) (frame col) + pair * gram row col) := by
    change ⟪second patch.chart patch.base row col, len⁻¹ • (raw slope - pair • point)⟫_ℝ = _
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, secondJet row col, sphereJets.2 row col]
    change len⁻¹ * (form (frame row) (frame col) - pair * (-⟪frame col, frame row⟫_ℝ)) =
      len⁻¹ * (form (frame row) (frame col) + pair * ⟪frame row, frame col⟫_ℝ)
    rw [real_inner_comm (frame row) (frame col)]
    ring
  change (∑ row, ∑ col, gram⁻¹ row col * secondForm patch.chart patch.base normal col row) = _
  have distribute (row col : Fin (dim + 4)) : gram⁻¹ row col * secondForm patch.chart patch.base normal col row =
      len⁻¹ * (gram⁻¹ row col * form (frame col) (frame row)) + (len⁻¹ * pair) * (gram⁻¹ row col * gram col row) := by
    rw [entries]
    ring
  simp_rw [distribute, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [contraction, invMetric]
  change len⁻¹ * _ + len⁻¹ * pair * ((dim + 4 : ℕ) : ℝ) =
    (((∑ index : Fin 5, ⟪bend (axis index), axis index⟫_ℝ) - ⟪bend matrix, matrix⟫_ℝ -
      ⟪bend tangent, tangent⟫_ℝ / lengthSq matrix value slope + (dim + 4 : ℝ) * pair) / len)
  push_cast
  ring

end Cartan.BindingDiskPatchTrace
