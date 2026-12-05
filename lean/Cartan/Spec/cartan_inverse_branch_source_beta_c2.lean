import Cartan.Defs

namespace Cartan.Spec

/-- Suppose inverseBranch holds and targetSq is jointly C² on (0,1) × (0,π/6). Then sourceBeta maps ℝ × (0,π/6) into (0,π/2) and is jointly C² on that open cylinder. -/
def cartan_inverse_branch_source_beta_c2 : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.inverseBranch moving param → ContDiffOn ℝ 2 (Function.uncurry (Cartan.targetSq moving param)) (Set.prod (Set.Ioo (0 : ℝ) 1) (Set.Ioo 0 (Real.pi / 6))) → Set.MapsTo (Function.uncurry (Cartan.sourceBeta moving param)) (Set.prod (Set.univ : Set ℝ) (Set.Ioo 0 (Real.pi / 6))) (Set.Ioo 0 (Real.pi / 2)) ∧ ContDiffOn ℝ 2 (Function.uncurry (Cartan.sourceBeta moving param)) (Set.prod (Set.univ : Set ℝ) (Set.Ioo 0 (Real.pi / 6)))

end Cartan.Spec
