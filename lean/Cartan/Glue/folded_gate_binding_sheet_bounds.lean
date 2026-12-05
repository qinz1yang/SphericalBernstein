import Cartan.Spec.folded_gate_binding_sheet_bounds
import Cartan.Spec.folded_gate_binding_polar_disk_projection
import Cartan.Spec.binding_polar_disk_graph_inverse
import Cartan.Spec.binding_embedded_disk_graph_smooth
import Cartan.Spec.folded_gate_binding_reduced_trace_equation
import Cartan.Spec.binding_reduced_graph_interior_jets
import Cartan.Spec.binding_disk_graph_sheet_window

namespace Cartan.Glue

open Folded SharpContinuation FoldedGateImages FoldedCenterPreparation BindingGateMatrixDisk

theorem folded_gate_binding_sheet_bounds :
    Cartan.Spec.folded_gate_binding_polar_disk_projection →
    Cartan.Spec.binding_polar_disk_graph_inverse →
    Cartan.Spec.binding_embedded_disk_graph_smooth →
    Cartan.Spec.folded_gate_binding_reduced_trace_equation →
    Cartan.Spec.binding_reduced_graph_interior_jets →
    Cartan.Spec.binding_disk_graph_sheet_window → Cartan.Spec.folded_gate_binding_sheet_bounds := by
  intro polar invert regular trace estimates window moving dim rows force tolerance large
  dsimp only
  intro tube _ ready buffer
  have caps : SmoothCapRows (fittedRows moving (parameter dim)) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  obtain ⟨_, _, _, _, forceSmooth, rotations, reflection, _⟩ := ready
  have signed : SignedForce dim force := ⟨forceSmooth, rotations, reflection⟩
  obtain ⟨width, positive, small, bound, disks⟩ := polar moving dim rows force large tube caps buffer
  let radius := width / 8
  let slab := width / 2
  have radiusPos : 0 < radius := by dsimp [radius]; linarith
  have radiusSmall : radius < 1 / 4 := by dsimp [radius]; linarith
  have slabPos : 0 < slab := by dsimp [slab]; linarith
  have slabSmall : slab < 1 / 4 := by dsimp [slab]; linarith
  intro states limit members _ point _ atBinding
  have graphs (index : ℕ) : ∃ height : Vec 5 → ℝ,
      GraphOn (states index).2 radius slab height ∧
      LipschitzOnWith (2 * bound) height (Metric.ball 0 radius) := by
    obtain ⟨projection, vertical, disk⟩ := disks _ (members index)
    exact invert dim _ width bound projection vertical positive small disk
  choose heights presents lipschitz using graphs
  have smooth (index : ℕ) : ContDiffOn ℝ DivergenceJets.smoothOrder (heights index) (Metric.ball 0 radius) := by
    obtain ⟨map, _, solution, _, image⟩ := members index
    exact regular dim _ radius slab _ _ (by omega) radiusPos radiusSmall slabPos slabSmall
      ⟨map, solution.embedding, image⟩ (presents index) (lipschitz index)
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis, EuclideanSpace.norm_single]
  refine window dim (fun index => (states index).2) heights radius slab (by omega)
    radiusPos radiusSmall slabPos slabSmall presents smooth ?_ point atBinding
  intro order
  obtain ⟨constant, estimate⟩ := estimates dim force axis radius (2 * bound) (by omega)
    forceSmooth unit radiusPos radiusSmall order
  refine ⟨constant, fun index => ?_⟩
  obtain ⟨scale, magnitude, equation⟩ := trace moving dim rows force large tube caps buffer signed
    _ (members index) radius slab _ radiusPos radiusSmall slabPos slabSmall (presents index) (smooth index) axis unit
  have scaleBound : |scale| ≤ 1 := by rw [magnitude]; linarith [(states index).1.property.1]
  exact estimate _ scale scaleBound (smooth index)
    (fun matrix inside => ((presents index).values matrix inside).trans (by linarith)) (lipschitz index) equation

end Cartan.Glue
