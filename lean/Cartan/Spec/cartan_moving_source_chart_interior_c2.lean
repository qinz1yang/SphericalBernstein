import Cartan.Defs

namespace Cartan.Spec

/-- Suppose closedChart holds, the parameter belongs to geoParams, and all 525 radial basis functions for 512 spans are C² on (0,1). Then targetSq is jointly C² on (0,1) × (0,π/6), and compactPoint is jointly C² on (0,π/2) × (0,π/6). -/
def cartan_moving_source_chart_interior_c2 : Prop :=
  ∀ (moving : Cartan.MovingData) (param : ℝ), Cartan.closedChart moving → Cartan.geoParams param → (∀ index : Fin 525, ContDiffOn ℝ 2 (Cartan.basisSpline (spans := 512) index) (Set.Ioo (0 : ℝ) 1)) → ContDiffOn ℝ 2 (Function.uncurry (Cartan.targetSq moving param)) (Set.prod (Set.Ioo (0 : ℝ) 1) (Set.Ioo 0 (Real.pi / 6))) ∧ ContDiffOn ℝ 2 (Function.uncurry (Cartan.compactPoint moving param)) (Set.prod (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Ioo 0 (Real.pi / 6)))

end Cartan.Spec
