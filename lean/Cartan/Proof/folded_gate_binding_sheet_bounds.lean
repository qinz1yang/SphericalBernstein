import Cartan.Spec.folded_gate_binding_sheet_bounds
import Cartan.Lib.BindingSheetPolarDisk
import Cartan.Lib.BindingSheetBoxGraphs
import Cartan.Proof.binding_polar_disk_graph_inverse
import Cartan.Proof.binding_embedded_disk_graph_smooth
import Cartan.Proof.folded_gate_meridian_coorientation
import Cartan.Proof.round_box_prescribed_graph_control
import Cartan.Proof.divergence_first_jet_interior_estimates
import Cartan.Proof.round_box_sheet_composition_bounds

noncomputable section

open Set Metric Filter
open scoped ContDiff NNReal

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation FoldedGateSheetLimits FoldedGateImages DivergenceJets

private theorem binding_box_bounds {rank : ℕ} {states : ℕ → State (rank+1)} {point : Sphere ((rank+1)+5)}
    (binding : point ∈ FoldedGateSheetLimits.binding (rank+1)) {force : Vec ((rank+1)+6) → ℝ} (forceReg : ContDiff ℝ ∞ force)
    (normals : ∀ index, ∃ normal, Round.UnitNormal ((rank+1)+4) (Round.inSpace ((states index).2 : Set _)) normal ∧
      FoldedGateNormalChart.SignedEquation (rank+1) ((states index).2 : Set _) normal force (states index).1 0)
    {radius slab : ℝ} (radPos : 0 < radius) (radSmall : radius < 1/4) (slabPos : 0 < slab) (slabSmall : slab < 1/4)
    (bound : ℝ≥0) (heights : ℕ → Vec 5 → ℝ) (disks : ∀ index, BindingGateMatrixDisk.GraphOn (states index).2 radius slab (heights index))
    (smooth : ∀ index, ContDiffOn ℝ ∞ (heights index) (ball 0 radius))
    (lipschitz : ∀ index, LipschitzOnWith bound (heights index) (ball 0 radius)) :
    BoundedSheetsAt (fun index => (states index).2) point := by
  obtain ⟨turn, center⟩ := BindingSheetFrame.binding_frame point binding
  let window := BindingSheetFrame.window turn (radius/8) slab
  have inside : point.val ∈ window.region := by
    change ‖(BindingSheetFrame.read turn point.val).1‖ < radius/8 ∧ 0 < (BindingSheetFrame.read turn point.val).2.1 ∧
      |(BindingSheetFrame.read turn point.val).2.2| < slab
    rw [center]; simpa using And.intro (by positivity : 0 < radius/8) slabPos
  obtain ⟨box, slope, charts⟩ := BindingSheetBoxGraphs.charts turn radPos radSmall slabPos slabSmall bound
  let fields index := BindingSheetBoxGraphs.normalized (rank := rank) (radius/8) (slab/2) (heights index)
  have presented (index : ℕ) : box.GraphOn (states index).2 (fields index) slope ∧
      window.Presents (states index).2 (box.sheet (fields index)) :=
    charts _ _ (disks index) (smooth index) (lipschitz index)
  obtain ⟨first, width, lower, upper, bounds, firstNonneg, widthPos, lowerPos, ordered, equations⟩ :=
    round_box_prescribed_graph_control (rank+1) box force forceReg slope
  have estimates (order : ℕ) : ∃ cap : ℝ, ∀ index, ∀ base ∈ ball 0 2, ‖iteratedFDeriv ℝ order (fields index) base‖ ≤ cap := by
    obtain ⟨cap, _, estimate⟩ := divergence_first_jet_interior_estimates ((rank+1)+4) (by omega) 0 2 3 first width lower upper
      bounds (by norm_num) (by norm_num) firstNonneg widthPos lowerPos ordered order
    refine ⟨cap, fun index => ?_⟩
    obtain ⟨normal, unit, prescribed⟩ := normals index
    obtain ⟨flux, source, equation⟩ := equations (states index) (fields index) normal (presented index).1 unit prescribed
    exact (estimate flux source (fields index) equation).2
  refine ⟨window, fun index => box.sheet (fields index), inside, Eventually.of_forall (fun index => (presented index).2), ?_⟩
  intro order
  obtain ⟨cap, capAt⟩ := round_box_sheet_composition_bounds (rank+1) box fields
    (fun index => ⟨(presented index).1.smooth, (presented index).1.value⟩) estimates order
  exact ⟨cap, Eventually.of_forall capAt⟩

theorem folded_gate_binding_sheet_bounds : Cartan.Spec.folded_gate_binding_sheet_bounds := by
  intro moving dim
  cases dim with
  | zero => intro _ _ _ large; omega
  | succ rank =>
    intro rows force tolerance large param sectionMap tube _ prepared buffer
    have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
    have signed : SignedForce (rank+1) force := ⟨prepared.2.2.2.2.1, prepared.2.2.2.2.2.1, prepared.2.2.2.2.2.2.1⟩
    obtain ⟨width, positive, small, bound, projections⟩ := BindingSheetPolarDisk.polar_projection moving (rank+1) rows force large tube caps buffer
    let radius := width/8
    let slab := width/2
    have radPos : 0 < radius := by dsimp [radius]; positivity
    have radSmall : radius < 1/4 := by dsimp [radius]; linarith
    have slabPos : 0 < slab := by dsimp [slab]; positivity
    have slabSmall : slab < 1/4 := by dsimp [slab]; linarith
    intro states limit members _ point _ binding
    have inverse (index : ℕ) : ∃ height, BindingGateMatrixDisk.GraphOn (states index).2 radius slab height ∧
        LipschitzOnWith (2 * bound) height (ball 0 radius) := by
      obtain ⟨projection, vertical, disk⟩ := projections _ (members index)
      exact binding_polar_disk_graph_inverse (rank+1) _ width bound projection vertical positive small disk
    choose heights disks lipschitz using inverse
    apply binding_box_bounds binding signed.1 _ radPos radSmall slabPos slabSmall (2*bound) heights disks _ lipschitz
    · intro index
      obtain ⟨map, angle, solution, jet, image⟩ := members index
      obtain ⟨normal, oriented, _, prescribed⟩ := folded_gate_meridian_coorientation moving (rank+1) large tube rows caps buffer
        force signed (states index).1 map angle solution jet
      rw [image] at oriented prescribed
      exact ⟨normal, oriented.unit, prescribed⟩
    · intro index
      obtain ⟨map, angle, solution, _, image⟩ := members index
      exact binding_embedded_disk_graph_smooth (rank+1) _ radius slab _ _ (by omega) radPos radSmall slabPos slabSmall
        ⟨map, solution.embedding, image⟩ (disks index) (lipschitz index)

end Cartan.Proof
