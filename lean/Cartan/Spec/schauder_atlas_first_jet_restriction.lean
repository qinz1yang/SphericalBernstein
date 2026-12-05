import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- A globally bounded first Hölder jet gives one bound for the restrictions to all radius-two chart balls. Any function with the same trace has these same chart jets. -/
def schauder_atlas_first_jet_restriction : Prop :=
  ∀ (dim amb : ℕ) (carrier : Set (Cartan.Vec amb)) (atlas : Cartan.PhysicalSchauderAtlas.Atlas dim amb carrier) (exponent bound : ℝ), 0 < exponent → exponent ≤ 1 → 0 ≤ bound → ∃ chartBound : ℝ, 0 ≤ chartBound ∧ ∀ (height first : Cartan.Vec amb → ℝ), Set.EqOn first height carrier → Cartan.EllipticRegularity.HolderJetBound Set.univ 1 exponent bound first → ∀ index : Fin atlas.count, Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 2) 1 exponent chartBound (height ∘ (atlas.patch index).chart)

end Cartan.Spec
