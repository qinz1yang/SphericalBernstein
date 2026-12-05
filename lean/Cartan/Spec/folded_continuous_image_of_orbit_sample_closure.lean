import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.PhysicalGraphPlacement

namespace Cartan.Spec

/-- A continuous map carrying unit meridian samples to unit samples with the same orbit parameters takes the entire closed orbit graph onto the other closed orbit graph. -/
def folded_continuous_image_of_orbit_sample_closure : Prop :=
  ∀ (dim : ℕ) (first second : Cartan.Field (Cartan.Vec 4)) (move : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)), Continuous move → (∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Cartan.SharpContinuation.labels, ‖first beta label‖ = 1 ∧ ‖second beta label‖ = 1 ∧ ∀ (axis : Cartan.Vec dim) (unit : ‖axis‖ = 1) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ), move (Cartan.PhysicalGraphPlacement.place rotation axis unit (first beta label)) = Cartan.PhysicalGraphPlacement.place rotation axis unit (second beta label)) → Set.image move (Cartan.Round.inSpace (closure (Cartan.FoldedEndpointOrbitClosure.samples dim first))) = Cartan.Round.inSpace (closure (Cartan.FoldedEndpointOrbitClosure.samples dim second))

end Cartan.Spec
