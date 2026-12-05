import Cartan.Defs
import Cartan.Lib.RoundPatchCalculus

namespace Cartan.Spec

/-- Two embedded patches of the same dimension through the same point of a set have the same spherical unit normals and the same trace in each such normal. -/
def round_patch_transport_oriented_trace : Prop :=
  ∀ (dim amb : ℕ) (surface : Set (Cartan.Round.Space amb)) (point : Cartan.Round.Space amb) (source target : Cartan.Round.Patch dim amb), source.At surface point → target.At surface point → ∀ normal : Cartan.Round.Space amb, Cartan.Round.NormalAt source normal → Cartan.Round.NormalAt target normal ∧ Cartan.Round.mean target.chart target.base normal = Cartan.Round.mean source.chart source.base normal

end Cartan.Spec
