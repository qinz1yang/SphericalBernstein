import Cartan.Defs
import Cartan.Lib.PhysicalSchauderLinearJets

namespace Cartan.Spec

/-- On an affine projection patch of the center, the unit normal has three continuous coordinate derivatives. The chart ray map has injective derivative in the combined base and height variables throughout the open tube. -/
def physical_schauder_patch_ray_rank : Prop :=
  ∀ (k : ℕ) (center : Cartan.PhysicalCenter) (normal : Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), Cartan.PhysicalSignedTube.SignedTube k center normal → ∀ (patch : Cartan.PhysicalSchauderAtlas.Patch (k + 4) (k + 6) (Cartan.PhysicalDistanceSchauder.centerSet k center)), ContDiffOn ℝ 3 (normal ∘ patch.chart) (Cartan.PhysicalSchauderAtlas.ball (k + 4) 3) ∧ ∀ point ∈ Cartan.PhysicalSchauderAtlas.ball (k + 4) 3, ∀ height ∈ Set.Ioo (-(1 / 1024 : ℝ)) (1 / 1024), Cartan.PhysicalSchauderLinearJets.rankAt patch.chart normal point height

end Cartan.Spec
