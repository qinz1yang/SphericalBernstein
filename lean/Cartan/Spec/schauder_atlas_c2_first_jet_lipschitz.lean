import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- For a single ambient C² height, its restrictions to the radius-two balls of a finite graph atlas have bounded values and bounded Lipschitz first derivatives with one common bound. -/
def schauder_atlas_c2_first_jet_lipschitz : Prop :=
  ∀ (dim amb : ℕ) (carrier : Set (Cartan.Vec amb)) (atlas : Cartan.PhysicalSchauderAtlas.Atlas dim amb carrier) (height : Cartan.Vec amb → ℝ), ContDiff ℝ 2 height → ∃ bound : ℝ, 0 ≤ bound ∧ ∀ index : Fin atlas.count, Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 1 1 bound (height ∘ (atlas.patch index).chart)

end Cartan.Spec
