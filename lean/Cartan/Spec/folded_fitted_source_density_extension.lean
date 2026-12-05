import Cartan.Defs
import Cartan.Lib.FoldedBindingSourceLoad

namespace Cartan.Spec

/-- The fitted radius times the physical trace has a continuous extension to the two angular edges at every interior source latitude. On the regular half chamber this extension equals the source density. -/
def folded_fitted_source_density_extension : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∃ value : ℝ × ℝ → ℝ, ContinuousOn value (Set.prod (Set.Ioo (0 : ℝ) (Real.pi / 2)) (Set.Icc (0 : ℝ) (Real.pi / 6))) ∧ ∀ beta label : ℝ, Cartan.interior beta label → value (beta, label) = Cartan.FoldedBindingSourceLoad.density dim fitted beta label

end Cartan.Spec
