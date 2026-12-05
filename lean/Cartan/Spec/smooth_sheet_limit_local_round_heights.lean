import Cartan.Defs
import Cartan.Lib.SheetLimitNormalCoordinates

namespace Cartan.Spec

/-- Near each limit point, the late sheets have unique lifts of the tube foot and local ambient heights with all derivatives tending uniformly to zero along the local limit image. -/
def smooth_sheet_limit_local_round_heights : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Cartan.FoldedGateSheetLimits.SmoothSheetLimit surfaces limit → ∀ tube : Cartan.SheetLimitNormalCoordinates.Tube limit normal, ∀ center ∈ Cartan.SheetLimitNormalCoordinates.carrier limit, Nonempty (Cartan.SheetLimitNormalCoordinates.LocalHeights surfaces limit normal tube center)

end Cartan.Spec
