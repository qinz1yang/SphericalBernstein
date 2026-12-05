import Cartan.Defs
import Cartan.Lib.FoldedSharpContinuation

namespace Cartan.Spec

/-- On the radial buffer and closed half chamber, the prepared and fitted inverse latitudes lie in one compact interior source window. Preparation makes their difference uniformly as small as prescribed. -/
def folded_slab_inverse_source_window : Prop :=
  ∀ (moving : Cartan.MovingData) (dim : ℕ), 8 ≤ dim → let param := Cartan.SharpContinuation.parameter dim; Cartan.Folded.BufferedTube moving param → let fitted := Cartan.Folded.roundSection moving (Cartan.Folded.fittedRows moving param); ∃ window : Set ℝ, IsCompact window ∧ window ⊆ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧ ∀ error : ℝ, 0 < error → Cartan.SharpContinuation.FineCenters moving dim (fun rows _ => ∀ logq : ℝ, Real.exp logq ∈ Set.Icc (1 / 3) 12 → ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6), let actualBeta := Cartan.Folded.sectionBeta (Cartan.Folded.roundSection moving rows) logq label; let fittedBeta := Cartan.Folded.sectionBeta fitted logq label; actualBeta ∈ window ∧ fittedBeta ∈ window ∧ |actualBeta - fittedBeta| ≤ error)

end Cartan.Spec
