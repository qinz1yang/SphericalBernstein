import Cartan.Defs
import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.FoldedCenterPreparation

namespace Cartan.Spec

/-- All cap-preserving rows have exactly the fitted source density outside one compact set of interior beta angles. The set is independent of the rows and of the label. -/
def folded_trace_source_cap_localization : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), let original := Cartan.Folded.fittedRows moving (Cartan.SharpContinuation.parameter dim); ∃ core : Set ℝ, IsCompact core ∧ core ⊆ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧ ∀ rows : Cartan.Folded.BandRows, Cartan.FoldedCenterPreparation.SmoothCapRows original rows → ∀ beta label, Cartan.interior beta label → beta ∉ core → Cartan.FoldedBindingSourceLoad.density dim (Cartan.Folded.roundSection moving rows) beta label = Cartan.FoldedBindingSourceLoad.density dim (Cartan.Folded.roundSection moving original) beta label

end Cartan.Spec
