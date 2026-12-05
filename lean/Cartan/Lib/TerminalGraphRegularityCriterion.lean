import Cartan.Lib.RegularSphereReparametrization
import Cartan.Lib.TerminalPhysicalGraphMinimality
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set

namespace Cartan.TerminalGraphRegularityCriterion

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalSignedTube

theorem endpoint_iff_regular {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (solves : Solves dim center 1 height) (gate : Gate dim center height (1 / 2000)) :
    (∃ endpoint : Sphere (dim+4) → Sphere (dim+5), Round.Embedding (dim := dim+4) endpoint ∧
      range endpoint = Round.graph (surface dim center) normal height ∧ Round.Minimal (dim+4) (Round.inSpace (range endpoint))) ↔
      Round.Regular (dim+4) (Round.inSpace (Round.graph (surface dim center) normal height)) := by
  constructor
  · rintro ⟨endpoint, embedding, same, _⟩
    let _ : NeZero dim := ⟨by omega⟩
    have : Nonempty (Sphere (dim+4)) := ⟨PhysicalSectionRealization.sourceFoot dim (0, 0)⟩
    rw [← same]
    exact (RoundVar.closedSurface_of_embedding (dim+4) (Sphere (dim+4)) endpoint embedding).2.2
  · intro regular
    exact RegularSphereReparametrization.terminal_of_regular_minimal tube solves gate regular
      (TerminalPhysicalGraphMinimality.terminal_minimal small tube bounds solves gate)

end Cartan.TerminalGraphRegularityCriterion
