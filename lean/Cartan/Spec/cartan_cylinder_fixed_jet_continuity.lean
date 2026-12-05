import Cartan.Defs

namespace Cartan.Spec

/-- For a nonnegative parameter satisfying branchNorm, suppose compactPoint is jointly C² on (0,π/2) × (0,π/6) and sourceBeta is jointly C² on ℝ × (0,π/6) with values in (0,π/2). Then for every real shift, fixed velocity in ℝ² and fixed real value, the evaluated shifted form is continuous on ℝ × (0,π/6). -/
def cartan_cylinder_fixed_jet_continuity : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), 0 ≤ param → Cartan.branchNorm moving param → ContDiffOn ℝ 2 (Function.uncurry (Cartan.compactPoint moving param)) (Set.prod (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ioo 0 (Real.pi / 6))) → Set.MapsTo (Function.uncurry (Cartan.sourceBeta moving param)) (Set.prod (Set.univ : Set ℝ) (Set.Ioo 0 (Real.pi / 6))) (Set.Ioo 0 (Real.pi / 2)) → ContDiffOn ℝ 2 (Function.uncurry (Cartan.sourceBeta moving param)) (Set.prod (Set.univ : Set ℝ) (Set.Ioo 0 (Real.pi / 6))) → ∀ (shift : ℝ) (velocity : Cartan.Coords 2) (value : ℝ), ContinuousOn (fun point : ℝ × ℝ => (Cartan.shiftedForm moving param shift point.1 point.2).eval velocity value) (Set.prod (Set.univ : Set ℝ) (Set.Ioo 0 (Real.pi / 6)))

end Cartan.Spec
