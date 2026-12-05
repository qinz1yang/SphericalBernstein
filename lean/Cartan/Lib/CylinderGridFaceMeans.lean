import Mathlib
import Cartan.Lib.MovingWindowForms
import Cartan.Lib.SharedFaceMatrixComparison

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.CylinderGridFaceMeans

open MovingWindowForms SharedFaceMatrixComparison

theorem test_smooth (test : Folded.chamberTests) : ContDiff ℝ ∞ test.val := by
  obtain ⟨height, ht⟩ := test
  induction ht using Submodule.span_induction with
  | mem height regular => exact regular.1
  | zero => exact contDiff_const
  | add first second _ _ hf hs => exact hf.add hs
  | smul scalar height _ regular => exact contDiff_const.smul regular

theorem test_seam (test : Folded.chamberTests) (radial : ℝ) : test.val (radial, 0) = 0 := by
  obtain ⟨height, ht⟩ := test
  change height (radial, 0) = 0
  induction ht using Submodule.span_induction with
  | mem height regular =>
    by_contra ne
    exact (lt_irrefl (0 : ℝ)) (regular.2.2 (subset_tsupport height ne)).2.1
  | zero => rfl
  | add first second _ _ hf hs => simp [Pi.add_apply, hf, hs]
  | smul scalar height _ regular => simp [Pi.smul_apply, regular]

theorem mass_pos {param : ℝ} (hp : 0 ≤ param) (logq : ℝ) : 0 < radialMass param logq := by
  unfold radialMass timeWeight timeRate
  split <;> positivity

theorem mass_smooth {param : ℝ} (hp : 0 ≤ param) : ContDiff ℝ ∞ (radialMass param) := by
  unfold radialMass timeRate timeWeight
  by_cases hz : param = 0 <;> simp [hz] <;> fun_prop (disch := (intros; positivity))

def gridHeight (param ref upper : ℝ) (test : Folded.chamberTests) (point : ℝ × ℝ) : ℝ :=
  let start := Real.log (leftCut upper)
  let radial := start + (Real.log 16 - start) / 256 * point.1
  √(radialMass param radial / radialMass ref radial) * test.val (radial, Real.pi / (6 * 56) * point.2)

theorem grid_smooth {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (test : Folded.chamberTests) :
    ContDiff ℝ ∞ (gridHeight param ref upper test) := by
  have hm := mass_smooth hp
  have hn := mass_smooth hr
  have ht := test_smooth test
  unfold gridHeight
  fun_prop (disch := (intros; first | exact (mass_pos hr _).ne' | exact (div_pos (mass_pos hp _) (mass_pos hr _)).ne'))

theorem cellHeight_smooth {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref)
    (upper : ℝ) (cell : Cell .cylinder) (test : Folded.chamberTests) :
    ContDiff ℝ ∞ (cellHeight param ref upper cell test).uncurry := by
  change ContDiff ℝ ∞ (fun point : ℝ × ℝ => gridHeight param ref upper test
    (cell.row.val + point.1, cell.col.val + point.2))
  apply (grid_smooth hp hr upper test).comp
  fun_prop

def curveAverage {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ)
    (curve : ℝ → ℝ × ℝ) (path_cont : Continuous curve) (weight : ℝ → ℝ) (hw : Continuous weight) :
    Folded.chamberTests →ₗ[ℝ] ℝ where
  toFun test := ∫ point in (0 : ℝ)..1, weight point * gridHeight param ref upper test (curve point)
  map_add' first second := by
    have first_i := (hw.mul ((grid_smooth hp hr upper first).continuous.comp path_cont)).intervalIntegrable
      (μ := volume) 0 1
    have second_i := (hw.mul ((grid_smooth hp hr upper second).continuous.comp path_cont)).intervalIntegrable
      (μ := volume) 0 1
    rw [← intervalIntegral.integral_add (f := fun point => weight point * gridHeight param ref upper first (curve point))
      (g := fun point => weight point * gridHeight param ref upper second (curve point)) first_i second_i]
    apply intervalIntegral.integral_congr
    intro point _
    simp [gridHeight, mul_add]
  map_smul' scalar test := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro point _
    simp [gridHeight, mul_left_comm]

def density (col : ℕ) (angle : ℝ) : ℝ := if col + 1 = 56 then 2 * (1 - angle) else 1

def radialMean {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (row col : ℕ) :=
  curveAverage hp hr upper (fun angle : ℝ => ((row : ℝ), (col : ℝ) + angle)) (by fun_prop)
    (density col) (by unfold density; split <;> fun_prop)

def angularMean {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (row col : ℕ) :=
  curveAverage hp hr upper (fun time : ℝ => ((row : ℝ) + time, (col : ℝ))) (by fun_prop)
    (fun _ => 1) continuous_const

def trace {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) :
    Folded.chamberTests →ₗ[ℝ] Coords Mesh.cylinder.faces :=
  LinearMap.pi fun index => if index.val % 111 < 56 then
    radialMean hp hr upper (index.val / 111) (index.val % 111) else
    angularMean hp hr upper (index.val / 111) (index.val % 111 - 55)

def cellMeans (cell : Cell .cylinder) (height : Field ℝ) : Coords 4 :=
  ![∫ angle in (0 : ℝ)..1, density cell.col.val angle * height 0 angle,
    ∫ angle in (0 : ℝ)..1, density cell.col.val angle * height 1 angle,
    ∫ time in (0 : ℝ)..1, height time 0,
    if cell.col.val + 1 < 56 then ∫ time in (0 : ℝ)..1, height time 1 else 0]

private theorem radial_id {row col : ℕ} (hr : row ≤ 256) (hc : col < 56) : row * 111 + col < Mesh.cylinder.faces := by
  change _ < 28472
  omega

private theorem read_radial {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ)
    (test : Folded.chamberTests) (row col : ℕ) (row_ok : row ≤ 256) (col_ok : col < 56) :
    trace hp hr upper test ⟨row * 111 + col, radial_id row_ok col_ok⟩ =
      radialMean hp hr upper row col test := by
  simp only [trace, LinearMap.pi_apply, if_pos col_ok,
    show (row * 111 + col) / 111 = row by omega, show (row * 111 + col) % 111 = col by omega]

private theorem angular_id {row col : ℕ} (hr : row < 256) (hp : 0 < col) (hc : col < 56) :
    row * 111 + 55 + col < Mesh.cylinder.faces := by
  change _ < 28472
  omega

private theorem read_angular {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ)
    (test : Folded.chamberTests) (row col : ℕ) (row_ok : row < 256) (col_pos : 0 < col) (col_ok : col < 56) :
    trace hp hr upper test ⟨row * 111 + 55 + col, angular_id row_ok col_pos col_ok⟩ =
      angularMean hp hr upper row col test := by
  simp only [trace, LinearMap.pi_apply, if_neg (show ¬ (row * 111 + 55 + col) % 111 < 56 by omega),
    show (row * 111 + 55 + col) / 111 = row by omega, show (row * 111 + 55 + col) % 111 - 55 = col by omega]

theorem trace_restriction {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref)
    (upper : ℝ) (test : Folded.chamberTests) (cell : Cell .cylinder) :
    restrictFaces cell (trace hp hr upper test) = cellMeans cell (cellHeight param ref upper cell test) := by
  have row_ok : cell.row.val < 256 := cell.row.isLt
  have col_ok : cell.col.val < 56 := cell.col.isLt
  funext side
  fin_cases side
  · rw [restrictFaces_of_id (index := ⟨_, radial_id row_ok.le col_ok⟩) (by rfl),
      read_radial hp hr upper test _ _ row_ok.le col_ok]
    simp [cellMeans, radialMean, curveAverage, gridHeight, cellHeight]
  · rw [restrictFaces_of_id (index := ⟨_, radial_id (Nat.succ_le_of_lt row_ok) col_ok⟩) (by rfl),
      read_radial hp hr upper test _ _ (Nat.succ_le_of_lt row_ok) col_ok]
    simp [cellMeans, radialMean, curveAverage, gridHeight, cellHeight]
  · change restrictFaces cell _ 2 = cellMeans cell _ 2
    by_cases seam : cell.col.val = 0
    · rw [restrictFaces_of_none (by simp [Cell.faceId, seam])]
      simp [cellMeans, cellHeight, seam, test_seam]
    · have pos : 0 < cell.col.val := Nat.pos_of_ne_zero seam
      have side_id : cell.faceId 2 = some (cell.row.val * 111 + 55 + cell.col.val) := by
        simp [Cell.faceId, Cell.present, Mesh.cols, seam]
      rw [restrictFaces_of_id (index := ⟨_, angular_id row_ok pos col_ok⟩) side_id,
        read_angular hp hr upper test _ _ row_ok pos col_ok]
      simp [cellMeans, angularMean, curveAverage, gridHeight, cellHeight]
  · change restrictFaces cell _ 3 = cellMeans cell _ 3
    by_cases present : cell.col.val + 1 < 56
    · have side_id : cell.faceId 3 = some (cell.row.val * 111 + 55 + (cell.col.val + 1)) := by
        simp [Cell.faceId, Cell.present, Mesh.cols, present]
        omega
      rw [restrictFaces_of_id (index := ⟨_, angular_id row_ok (Nat.zero_lt_succ _) present⟩) side_id,
        read_angular hp hr upper test _ _ row_ok (Nat.zero_lt_succ _) present]
      simp [cellMeans, angularMean, curveAverage, gridHeight, cellHeight, present]
    · rw [restrictFaces_of_none (by simp [Cell.faceId, Cell.present, Mesh.cols, present])]
      simp [cellMeans, present]

end Cartan.CylinderGridFaceMeans
