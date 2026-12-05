import Cartan.Defs
import Cartan.Lib.FoldedGateSheetLimits

namespace Cartan.Spec

/-- Smooth single sheets converging to an embedded sphere are eventually round normal graphs for a common unit normal. Their scalar offsets have globally smooth ambient extensions with every ambient derivative tending uniformly to zero along the limit. -/
def smooth_sheet_limit_ambient_offsets : Prop :=
  ∀ (dim : ℕ) (surfaces : ℕ → Cartan.FoldedGateImages.Surface dim) (limit : Cartan.FoldedGateImages.Surface dim), Cartan.FoldedCenterPreparation.SphereImage dim (limit : Set (Cartan.Sphere (dim + 5))) → Cartan.FoldedGateSheetLimits.SmoothSheetLimit surfaces limit → Cartan.FoldedGateSheetLimits.NormalOffsets surfaces limit

end Cartan.Spec
