import Cartan.Defs
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.FoldedGateNormalChart

namespace Cartan.Spec

/-- If a closed hypersurface is the closure of meridian orbits, a smooth signed speed vanishing on all the generating meridians vanishes on the entire hypersurface. -/
def folded_speed_zero_on_orbit_closure : Prop :=
  ∀ (dim : ℕ) (graph : Cartan.Field (Cartan.Vec 4)) (surface : Set (Cartan.Sphere (dim + 5))), surface = closure (Cartan.FoldedEndpointOrbitClosure.samples dim graph) → Cartan.Round.ClosedSurface (dim + 4) surface → ∀ speed : Cartan.Vec (dim + 6) → ℝ, Cartan.Round.SmoothAlong (dim + 4) (Cartan.Round.inSpace surface) speed → Cartan.FoldedGateNormalChart.SignedOn dim surface speed → (∀ beta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ Cartan.SharpContinuation.labels, ∀ axis : Cartan.Vec dim, ‖axis‖ = 1 → speed (Cartan.Folded.meridianPoint axis (graph beta label)) = 0) → ∀ point ∈ Cartan.Round.inSpace surface, speed point = 0

end Cartan.Spec
