import Cartan.Proof.binding_disk_graph_sheet_window.Frame

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetFrame

def lift {rank : ℕ} (turn : Turn rank) (input : Vec (rank + 5) × ℝ) : Vec ((rank + 1) + 6) :=
  pack turn input.1 (Real.sqrt (1 - ‖input.1‖ ^ 2 - input.2 ^ 2)) input.2

def matrixAt {rank : ℕ} (scale : ℝ) (base : Vec (rank + 5)) : Vec 5 :=
  (pairSplit rank 5 (scale • base)).2

def chart {rank : ℕ} (turn : Turn rank) (scale : ℝ) (height : Vec 5 → ℝ) :
    FoldedGateSheetLimits.SheetMap (rank + 1) :=
  fun base => lift turn (scale • base, height (matrixAt scale base))

def window {rank : ℕ} (turn : Turn rank) (scale slab : ℝ) : FoldedGateSheetLimits.Window (rank + 1) where
  region := {point | ‖(read turn point).1‖ < scale ∧ 0 < (read turn point).2.1 ∧ |(read turn point).2.2| < slab}
  region_open := ((isOpen_lt (read_smooth turn).continuous.fst.norm continuous_const).inter
    ((isOpen_lt continuous_const (read_smooth turn).continuous.snd.fst).inter
      (isOpen_lt (read_smooth turn).continuous.snd.snd.abs continuous_const)))
  coordinate := fun point => scale⁻¹ • (read turn point).1
  coordinate_smooth := (read_smooth turn).fst.const_smul scale⁻¹

theorem matrix_le {rank : ℕ} (base : Vec (rank + 5)) : ‖(pairSplit rank 5 base).2‖ ≤ ‖base‖ := by
  have normSplit := pair_norm rank 5 base
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖(pairSplit rank 5 base).1‖])

theorem scale_short {rank : ℕ} {base : Vec (rank + 5)} {radius : ℝ}
    (positive : 0 < radius) (member : base ∈ ball 0 2) : ‖(radius / 8) • base‖ < radius / 2 := by
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ radius / 8)]
  have short : ‖base‖ < 2 := mem_ball_zero_iff.mp member
  nlinarith [mul_lt_mul_of_pos_left short positive]

theorem scale_matrix_mem {rank : ℕ} {base : Vec (rank + 5)} {radius : ℝ}
    (positive : 0 < radius) (member : base ∈ ball 0 2) : matrixAt (radius / 8) base ∈ ball 0 (radius / 2) :=
  mem_ball_zero_iff.mpr <| (matrix_le _).trans_lt (scale_short positive member)

theorem radicand_pos {rank : ℕ} {base : Vec (rank + 5)} {value : ℝ}
    (baseShort : ‖base‖ ≤ 1 / 2) (valueShort : |value| ≤ 1 / 2) : 0 < 1 - ‖base‖ ^ 2 - value ^ 2 := by
  have lower : -(1 / 2 : ℝ) ≤ ‖base‖ := by linarith [norm_nonneg base]
  nlinarith [sq_le_sq' lower baseShort, sq_le_sq' (abs_le.mp valueShort).1 (abs_le.mp valueShort).2]

theorem lift_smooth {rank : ℕ} (turn : Turn rank) {input : Vec (rank + 5) × ℝ}
    (member : input ∈ closedBall 0 (1 / 2)) : ContDiffAt ℝ ∞ (lift turn) input := by
  have short : max ‖input.1‖ |input.2| ≤ 1 / 2 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_closedBall_zero_iff.mp member
  have root := radicand_pos (le_max_left _ _ |>.trans short) (le_max_right _ _ |>.trans short)
  apply (pack_smooth turn).contDiffAt.comp (f := fun arg : Vec (rank + 5) × ℝ =>
    (arg.1, Real.sqrt (1 - ‖arg.1‖ ^ 2 - arg.2 ^ 2), arg.2)) input
  have normReg : ContDiffAt ℝ ∞ (fun arg : Vec (rank + 5) × ℝ => ‖arg.1‖ ^ 2) input :=
    contDiffAt_fst.norm_sq ℝ
  exact contDiffAt_fst.prodMk ((((contDiffAt_const.sub normReg).sub
    (contDiffAt_snd.pow 2)).sqrt root.ne').prodMk contDiffAt_snd)

end Cartan.BindingSheetFrame
