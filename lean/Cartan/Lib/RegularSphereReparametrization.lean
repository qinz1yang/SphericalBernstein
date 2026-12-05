import Cartan.Lib.RegularImageCoordinates
import Cartan.Lib.SmoothSphereReadback
import Cartan.Lib.PhysicalTubeHeightEmbedding

noncomputable section

open Set Manifold
open scoped ContDiff Manifold

namespace Cartan.RegularSphereReparametrization

open Round

theorem smooth_embedding_of_regular_image {dim : ℕ} (dimension : 2 ≤ dim)
    {original : Sphere dim → Sphere (dim+1)} (embedded : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim+1)) 2 original)
    (regular : Regular dim (inSpace (range original))) :
    ∃ endpoint : Sphere dim → Sphere (dim+1), Embedding (dim := dim) endpoint ∧ range endpoint = range original := by
  obtain ⟨back, forward, transform, backReg, forwardReg, reg, inverseReg, reads⟩ := SmoothSphereReadback.smooth_readback embedded
  have onto := SmoothSphereReadback.sphere_surjective dimension transform reg inverseReg (fun old => (reads old).2.1)
  choose select selects using onto
  let endpoint := original ∘ select
  have recovered (old : Sphere dim) : select ⟨transform old.val, mem_sphere_zero_iff_norm.mpr (reads old).2.1⟩ = old :=
    Subtype.ext (transform.injective (selects _))
  have sameRange : range endpoint = range original := by
    ext point
    constructor
    · rintro ⟨source, rfl⟩; exact mem_range_self _
    · rintro ⟨source, rfl⟩
      exact ⟨_, congrArg original (recovered source)⟩
  refine ⟨endpoint, RegularImageCoordinates.smooth_embedding forwardReg backReg ?_ ?_ (sameRange.symm ▸ regular), sameRange⟩
  · intro source
    exact (congrArg forward (selects source)).symm.trans (reads (select source)).2.2
  · intro source
    exact (reads (select source)).1.trans (selects source)

theorem terminal_of_regular_minimal {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    {height : PhysicalDistanceHomotopy.Height dim} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (solves : PhysicalDistanceHomotopy.Solves dim center 1 height) (gate : PhysicalDistanceHomotopy.Gate dim center height (1 / 2000))
    (regular : Regular (dim+4) (inSpace (graph (PhysicalSignedTube.surface dim center) normal height)))
    (minimal : Round.Minimal (dim+4) (inSpace (graph (PhysicalSignedTube.surface dim center) normal height))) :
    ∃ endpoint : Sphere (dim+4) → Sphere (dim+5), Embedding (dim := dim+4) endpoint ∧
      range endpoint = graph (PhysicalSignedTube.surface dim center) normal height ∧ Round.Minimal (dim+4) (inSpace (range endpoint)) := by
  obtain ⟨original, embedding, realizes⟩ := PhysicalTubeHeightEmbedding.exists_embedding_of_gated_solution tube solves gate
  obtain ⟨endpoint, smooth, same⟩ := smooth_embedding_of_regular_image (by omega) embedding (realizes.symm ▸ regular)
  exact ⟨endpoint, smooth, same.trans realizes, (same.trans realizes).symm ▸ minimal⟩

end Cartan.RegularSphereReparametrization
