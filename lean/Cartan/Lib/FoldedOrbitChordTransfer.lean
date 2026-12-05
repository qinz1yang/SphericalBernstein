import Cartan.Lib.FoldedSpectralChord
import Cartan.Lib.PhysicalChamberOrbitChords

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.FoldedOrbitChordTransfer

open PhysicalChamberOrbitChords

def Sorted (coord : Vec 4) : Prop :=
  Polar.eigenvalues coord 1 ≤ Polar.eigenvalues coord 2 ∧ Polar.eigenvalues coord 2 ≤ Polar.eigenvalues coord 0

theorem monovary_of_sorted {coord next : Vec 4} (first : Sorted coord) (second : Sorted next) :
    Monovary (Polar.eigenvalues coord) (Polar.eigenvalues next) := by
  obtain ⟨firstLeft, firstRight⟩ := first
  obtain ⟨secondLeft, secondRight⟩ := second
  intro row col less
  fin_cases row <;> fin_cases col <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at * <;> linarith

theorem matrix_eq (rotation : Rotation) (coord : Vec 4) :
    (block rotation coord).val = FoldedSpectralChord.orbit rotation (Polar.eigenvalues coord) := by
  change rotation.val * (frame _).val * rotation.valᵀ = _
  rw [Polar.section_frame_diagonal]
  rfl

theorem identity_matrix_sq (coord next : Vec 4) :
    ‖block 1 coord - block 1 next‖ ^ 2 = ∑ row, (Polar.eigenvalues coord row - Polar.eigenvalues next row) ^ 2 := by
  change ‖(block 1 coord).val - (block 1 next).val‖ ^ 2 = _
  rw [matrix_eq, matrix_eq]
  simp [FoldedSpectralChord.orbit, Matrix.diagonal_sub, Matrix.frobenius_norm_diagonal,
    EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem ordered_block_le (left right : Rotation) {coord next : Vec 4} (first : Sorted coord) (second : Sorted next) :
    ‖block 1 coord - block 1 next‖ ^ 2 ≤ ‖block left coord - block right next‖ ^ 2 := by
  rw [identity_matrix_sq]
  change _ ≤ ‖(block left coord).val - (block right next).val‖ ^ 2
  rw [matrix_eq, matrix_eq]
  exact FoldedSpectralChord.ordered_diagonal_le left right (monovary_of_sorted first second)

theorem section_chord_le {dim : ℕ} {axis other : Vec dim} (unit : ‖axis‖ = 1) (unitOther : ‖other‖ = 1)
    (left right : Rotation) {coord next : Vec 4} (first : Sorted coord) (second : Sorted next)
    (positive : 0 ≤ coord 2) (positiveOther : 0 ≤ next 2) :
    dist coord next ≤ dist (placed left axis coord) (placed right other next) := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [← same_axis_dist unit, placed_dist_sq, placed_dist_sq]
  have axial := abs_norm_sub_norm_le (coord 2 • axis) (next 2 • other)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg positive, abs_of_nonneg positiveOther,
    unit, unitOther, mul_one] at axial
  rw [← sub_smul, norm_smul, unit, mul_one, Real.norm_eq_abs]
  linarith [(sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr axial, ordered_block_le left right first second]

theorem same_frame_block (rotation : Rotation) (coord next : Vec 4) :
    ‖block rotation coord - block rotation next‖ = ‖block 1 coord - block 1 next‖ := by
  have linear (rot : Rotation) : block rot coord - block rot next = conjugate rot
      (frame !₂[coord 0, coord 1, 0, 0, 0] - frame !₂[next 0, next 1, 0, 0, 0]) := by
    apply Subtype.ext
    change _ * _ * _ - _ * _ * _ = _ * (_ - _) * _
    rw [mul_sub, sub_mul]
  rw [linear, linear, Polar.norm_polar_conjugate, Polar.norm_polar_conjugate]

theorem same_frame_placed {dim : ℕ} (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (coord next : Vec 4) :
    dist (placed rotation axis coord) (placed rotation axis next) = dist coord next := by
  rw [← same_axis_dist unit]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [placed_dist_sq, placed_dist_sq, same_frame_block]

theorem same_frame_source {dim : ℕ} (rotation : Rotation) {axis : Vec dim} (unit : ‖axis‖ = 1) (pair next : ℝ × ℝ) :
    dist (source rotation axis (reference pair)) (source rotation axis (reference next)) = dist (reference pair) (reference next) := by
  rw [← reference_dist unit]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [source_dist_sq, source_dist_sq, same_frame_block]

theorem fixed_orbit_le {dim : ℕ} (left right : Rotation) (axis other : Vec dim)
    {coord target : Vec 4} {bound : ℝ} (nonnegative : 0 ≤ bound) (axial : |coord 2| ≤ bound * |target 2|)
    (gaps : ∀ row col, |Polar.eigenvalues coord row - Polar.eigenvalues coord col| ≤
      bound * |Polar.eigenvalues target row - Polar.eigenvalues target col|) :
    dist (source left axis coord) (source right other coord) ≤ bound * dist (placed left axis target) (placed right other target) := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg nonnegative dist_nonneg)).mp
  rw [mul_pow, source_dist_sq, placed_dist_sq, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, mul_add, mul_pow, mul_pow]
  apply add_le_add
  · have scalar := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg nonnegative (abs_nonneg _))).mpr axial
    simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right scalar (sq_nonneg ‖axis - other‖)
  · have matrixBound := FoldedSpectralChord.fixed_orbit_control nonnegative gaps left right
    change ‖(block left coord).val - (block right coord).val‖ ^ 2 ≤ bound ^ 2 * ‖(block left target).val - (block right target).val‖ ^ 2
    simp only [matrix_eq, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonnegative (norm_nonneg _))).mpr matrixBound

theorem transfer {dim : ℕ} (left right : Rotation) {axis other : Vec dim} (unit : ‖axis‖ = 1) (unitOther : ‖other‖ = 1)
    (pair next : ℝ × ℝ) {coord target : Vec 4} {orbitBound meridianBound : ℝ}
    (orbitPos : 0 ≤ orbitBound) (meridianPos : 0 ≤ meridianBound)
    (axial : |reference pair 2| ≤ orbitBound * |coord 2|)
    (gaps : ∀ row col, |Polar.eigenvalues (reference pair) row - Polar.eigenvalues (reference pair) col| ≤
      orbitBound * |Polar.eigenvalues coord row - Polar.eigenvalues coord col|)
    (first : Sorted coord) (second : Sorted target) (positive : 0 ≤ coord 2) (positiveOther : 0 ≤ target 2)
    (meridian : dist (reference pair) (reference next) ≤ meridianBound * dist coord target) :
    dist (source left axis (reference pair)) (source right other (reference next)) ≤
      (2 * orbitBound + meridianBound) * dist (placed left axis coord) (placed right other target) := by
  have canonical := section_chord_le unit unitOther left right first second positive positiveOther
  have sourceTriangle := dist_triangle (source left axis (reference pair)) (source right other (reference pair)) (source right other (reference next))
  have targetTriangle := dist_triangle (placed left axis coord) (placed right other target) (placed right other coord)
  rw [same_frame_source right unitOther] at sourceTriangle
  rw [same_frame_placed right unitOther, dist_comm target coord] at targetTriangle
  have fixedChord := fixed_orbit_le left right axis other orbitPos axial gaps
  linarith only [sourceTriangle, fixedChord, mul_le_mul_of_nonneg_left targetTriangle orbitPos,
    mul_le_mul_of_nonneg_left canonical orbitPos, meridian, mul_le_mul_of_nonneg_left canonical meridianPos]

end Cartan.FoldedOrbitChordTransfer
