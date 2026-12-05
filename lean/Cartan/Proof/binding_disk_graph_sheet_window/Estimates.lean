import Cartan.Proof.binding_disk_graph_sheet_window.Chart
import Cartan.Lib.BindingSheetUniformJets

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetFrame

open BindingSheetUniformJets

theorem chart_estimates {rank : ℕ} (turn : Turn rank) {radius slab : ℝ}
    (radPos : 0 < radius) (radSmall : radius < 1 / 4) (slabSmall : slab < 1 / 4)
    (surfaces : ℕ → FoldedGateImages.Surface (rank + 1)) (heights : ℕ → Vec 5 → ℝ)
    (graphs : ∀ index, BindingGateMatrixDisk.GraphOn (surfaces index) radius slab (heights index))
    (smooth : ∀ index, ContDiffOn ℝ ∞ (heights index) (ball 0 radius))
    (est : ∀ order : ℕ, ∃ bound : ℝ, ∀ index, ∀ matrix ∈ ball 0 (radius / 2),
      ‖iteratedFDeriv ℝ order (heights index) matrix‖ ≤ bound) :
    UniformOn (fun index => chart turn (radius / 8) (heights index)) (ball 0 2) := by
  let scale := radius / 8
  have nested : ball (0 : Vec 5) (radius / 2) ⊆ ball 0 radius := ball_subset_ball (by linarith)
  have heightReg : UniformOn heights (ball 0 (radius / 2)) := ⟨fun index => (smooth index).mono nested, est⟩
  have scaleReg : UniformOn (fun _ (base : Vec (rank + 5)) => scale • base) (ball 0 2) :=
    fixed (isCompact_closedBall _ 2) ball_subset_closedBall (fun _ _ => by fun_prop)
  have matrixReg : UniformOn (fun _ => matrixAt (rank := rank) scale) (ball 0 2) :=
    fixed (isCompact_closedBall _ 2) ball_subset_closedBall (fun _ _ => by unfold matrixAt; fun_prop)
  have scalarReg := heightReg.comp matrixReg isOpen_ball isOpen_ball (fun _ _ member => scale_matrix_mem radPos member)
  have liftReg : UniformOn (fun _ => lift turn) (ball 0 (1 / 2)) :=
    fixed (isCompact_closedBall _ _) ball_subset_closedBall (fun _ member => lift_smooth turn member)
  apply liftReg.comp (scaleReg.pair scalarReg isOpen_ball) isOpen_ball isOpen_ball
  intro index base member
  have short := scale_short radPos member
  have matrixMem := nested (scale_matrix_mem radPos member)
  have valShort := (graphs index).values _ matrixMem
  apply mem_ball_zero_iff.mpr
  change max ‖(radius / 8) • base‖ ‖heights index (matrixAt (radius / 8) base)‖ < 1 / 2
  rw [Real.norm_eq_abs]
  exact max_lt (by linarith) (by linarith)

end Cartan.BindingSheetFrame
