import Cartan.Defs
import Cartan.Lib.FoldedSlabDistanceFrame

namespace Cartan.Spec

/-- On a regular positive buffered ray of absolute offset at most 2^(-23), suppose the slice fiber satisfies WithinBudget and the parallel quadratic form has bound 1201/100. For every rotation, a C2 field reading offsets on the larger open positive ray domain has gradient length at most 1301/1000 and Hessian bound 1201/100 for all ambient test vectors. -/
def folded_slab_principal_distance_frame : Prop :=
  ∀ (param : ℝ), 0 < param → ∀ sectionMap : Cartan.Field (Cartan.Vec 4), let points := Cartan.Folded.sectionSlice sectionMap; Cartan.FoldedChamberHessianFiber.Regular points → ∀ distance : Cartan.AngularCylinder.Point 6 → ℝ, Cartan.FoldedSlabDistanceFrame.ReadsPositive param sectionMap distance → ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3 : ℝ) 12 → ∀ label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), ∀ offset : ℝ, |offset| ≤ 1 / 2 ^ 23 → let fiber := Cartan.FoldedChamberHessianFiber.dataAt points param logq label; fiber.WithinBudget → Cartan.FoldedSlabDistanceFrame.parallelFormBound fiber (Cartan.FoldedSlabDistanceFrame.timeEntry points param logq label) offset (1201 / 100) → ∀ rotation : Cartan.FoldedBindingDisk.Rotation, let point := Cartan.FoldedCoreSlab.ray param sectionMap logq label offset rotation; Cartan.AngularCylinder.length (Cartan.AngularCylinder.grad distance point) ≤ 1301 / 1000 ∧ Cartan.AngularCylinder.hessianBound distance point (1201 / 100)

end Cartan.Spec
