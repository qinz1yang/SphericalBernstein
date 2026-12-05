import Cartan.Defs
import Cartan.Lib.FoldedSlabDistanceFrame

namespace Cartan.Spec

/-- Positive-chamber estimates for every smooth field reading the offset pass to the full signed carrier by reflection and continuity along constant-offset meridians. This includes the seam and the two focal walls for any height satisfying the value gate. -/
def folded_core_slab_reflected_offset_reader_closure : Prop :=
  ∀ (moving : Cartan.MovingData) (rows : Cartan.Folded.BandRows) (param speed curvature : ℝ), let sectionMap := Cartan.Folded.roundSection moving rows; (∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3 : ℝ) 12 → ∀ offset : ℝ, ContinuousOn (fun label => Cartan.parallelSlice (Cartan.Folded.sectionSlice sectionMap) logq label offset) Cartan.SharpContinuation.labels) → (∀ distance : Cartan.AngularCylinder.Point 6 → ℝ, Cartan.FoldedSlabDistanceFrame.ReadsPositive param sectionMap distance → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3 : ℝ) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label offset rotation; Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad distance point) ≤ speed ∧ Cartan.AngularCylinder.hessianBound distance point curvature) → ∀ height : Cartan.Field ℝ, (∀ logq label, label ∈ Cartan.SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23) → ∀ graph : Cartan.AngularCylinder.LevelGraph 6, Cartan.FoldedCoreSlab.Presents param sectionMap height graph → ∀ point ∈ Cartan.FoldedCoreSlab.bufferCarrier param graph, Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad graph.distance point) ≤ speed ∧ Cartan.AngularCylinder.hessianBound graph.distance point curvature

end Cartan.Spec
