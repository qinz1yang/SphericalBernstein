import Cartan.Defs
import Cartan.Lib.PhysicalSchauderAtlas

namespace Cartan.Spec

/-- Unit-ball second Hölder jet bounds on a finite graph atlas give a global second Hölder jet bound for the ambient extension formed with its cutoffs and affine projections. The extension agrees with the original trace on the entire carrier. -/
def schauder_atlas_second_jet_extension : Prop :=
  ∀ (dim amb : ℕ) (carrier : Set (Cartan.Vec amb)) (atlas : Cartan.PhysicalSchauderAtlas.Atlas dim amb carrier) (beta bound : ℝ), 0 < beta → beta ≤ 1 → 0 ≤ bound → ∃ cap : ℝ, 0 ≤ cap ∧ ∀ height : Cartan.Vec amb → ℝ, (∀ index : Fin atlas.count, Cartan.EllipticRegularity.HolderJetBound (Cartan.PhysicalSchauderAtlas.ball dim 1) 2 beta bound (height ∘ (atlas.patch index).chart)) → Set.EqOn (atlas.extend height) height carrier ∧ Cartan.EllipticRegularity.HolderJetBound Set.univ 2 beta cap (atlas.extend height)

end Cartan.Spec
