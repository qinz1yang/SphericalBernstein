import Cartan.Defs
import Cartan.Lib.SheetLimitNormalCoordinates

namespace Cartan.Spec

/-- A fixed finite smooth partition combines compatible local heights into global smooth offsets, preserving all derivative limits on the compact limit image. -/
def smooth_sheet_limit_glue_ambient_heights : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateSheetLimits.SmoothSheetLimit surfaces limit → Cartan.Round.UnitNormal (dim + 4) (Cartan.SheetLimitNormalCoordinates.carrier limit) normal → ∀ tube : Cartan.SheetLimitNormalCoordinates.Tube limit normal, (∀ center ∈ Cartan.SheetLimitNormalCoordinates.carrier limit, Nonempty (Cartan.SheetLimitNormalCoordinates.LocalHeights surfaces limit normal tube center)) → Cartan.FoldedGateSheetLimits.NormalOffsets surfaces limit

end Cartan.Spec
