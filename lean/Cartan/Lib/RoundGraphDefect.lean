import Cartan.Lib.InteriorHolderJetCompactness
import Cartan.Lib.SignedNormalHolderChart

noncomputable section

namespace Cartan.RoundGraphDefect

def HasPatchValues {dim : ℕ} (surface : Set (Sphere (dim + 5)))
    (normal : Vec (dim + 6) → Vec (dim + 6)) (force : Vec (dim + 6) → ℝ)
    (time : ℝ) (height values : Vec (dim + 6) → ℝ) : Prop :=
  ∀ point (patch : Round.Patch (dim + 4) (dim + 6)), patch.At (Round.inSpace surface) point →
    values point = Round.graphTrace patch.chart (normal ∘ patch.chart) (height ∘ patch.chart) patch.base -
      (1 - time) * force (Round.normalPoint point (normal point) (height point))

abbrev JetSymbol (amb : ℕ) := ℝ × Vec amb × InteriorHolderJetCompactness.SecondJet amb → ℝ

def sample {amb : ℕ} (symbol : JetSymbol amb) (time : ℝ) (height : Vec amb → ℝ) (point : Vec amb) : ℝ :=
  symbol (time, point, InteriorHolderJetCompactness.secondJet height point)

end Cartan.RoundGraphDefect
