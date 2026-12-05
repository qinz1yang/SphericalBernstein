import Cartan.Defs
import Cartan.Lib.FoldedGateSheetLimits

namespace Cartan.Spec

/-- Local single sheets with uniform bounds at each derivative order along a Vietoris convergent sequence admit one subsequence converging smoothly in charts that cover the prescribed compact limit. -/
def compact_sheets_diagonal_extraction : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim), Filter.Tendsto surfaces Filter.atTop (nhds limit) → (∀ point ∈ (limit : Set (Cartan.Sphere (dim + 5))), Cartan.FoldedGateSheetLimits.BoundedSheetsAt surfaces point) → ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ Cartan.FoldedGateSheetLimits.SmoothSheetLimit (surfaces ∘ subseq) limit

end Cartan.Spec
