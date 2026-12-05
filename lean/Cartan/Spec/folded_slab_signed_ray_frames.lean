import Cartan.Defs
import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Lib.FoldedContactGram
import Cartan.Lib.FoldedChamberHessianFiber

namespace Cartan.Spec

/-- Sufficiently fine centers have the prepared meridian frame and fiber bounds on both open signed half chambers, with distinct eigenvalues at every allowed offset. Each fixed-offset ray is continuous in the label up to both walls. -/
def folded_slab_signed_ray_frames : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → Cartan.Folded.CylinderBounds moving param → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => let sectionMap := Cartan.Folded.roundSection moving rows; let points := Cartan.Folded.sectionSlice sectionMap; ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → (∀ (offset : ℝ) (rotation : Cartan.FoldedBindingDisk.Rotation), |offset| ≤ 1 / 2 ^ 23 → ContinuousOn (fun label => Cartan.FoldedCoreSlab.ray param sectionMap logq label offset rotation) Cartan.SharpContinuation.labels) ∧ ∀ label : ℝ, |label| ∈ Set.Ioo 0 (Real.pi / 6) → Cartan.FoldedContactGram.Frame points param logq label ∧ (Cartan.FoldedChamberHessianFiber.dataAt points param logq label).WithinBudget ∧ ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → ∀ index : Fin 3, Cartan.sliceGap (Cartan.parallelSlice points logq label offset) index ≠ 0)

end Cartan.Spec
