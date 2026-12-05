import Cartan.Defs
import Cartan.Lib.FoldedSourceTraceExtension

namespace Cartan.Spec

/-- For a jointly twice continuously differentiable family at a regular base point, the radius-weighted trace with the focal gap divided extends continuously in all variables. The hypotheses give the axial and orbit denominators and the two wall zeros explicitly. -/
def folded_trace_divided_density_continuous : Prop :=
  ∀ (Space : Type) [NormedAddCommGroup Space] [NormedSpace ℝ Space] (dim : ℕ) (family : Space → Cartan.Field (Cartan.Vec 4)) (base : Space) (beta label : ℝ), ContDiffAt ℝ 2 (fun arg : Space × ℝ × ℝ => family arg.1 arg.2.1 arg.2.2) (base, beta, label) → family base beta label 2 ≠ 0 → LinearIndependent ℝ (Cartan.FoldedSourceTraceExtension.columns (family base) beta label) → (∀ index : Fin 3, Cartan.FoldedSourceTraceExtension.dividedGap (family base) beta label index ≠ 0) → (∀ change radial, DifferentiableAt ℝ (Function.uncurry (family change)) (radial, Cartan.FoldedMeridianWall.wallAngle) → Cartan.FoldedSourceTraceExtension.WallZeros (family change) radial) → ContinuousAt (fun arg : Space × ℝ × ℝ => Cartan.FoldedSourceTraceExtension.resolvedDensity dim (family arg.1) arg.2.1 arg.2.2) (base, beta, label)

end Cartan.Spec
