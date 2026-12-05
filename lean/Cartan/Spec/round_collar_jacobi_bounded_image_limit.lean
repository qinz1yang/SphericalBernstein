import Cartan.Defs
import Cartan.Lib.SignedNormalHolderChart

namespace Cartan.Spec

/-- A pointwise trace limit of Jacobi images of a bounded sequence of order-two collar heights belongs to the Jacobi range whenever the limit is an order-zero collar load. -/
def round_collar_jacobi_bounded_image_limit : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))), Cartan.Round.Regular (dim + 4) (Cartan.Round.inSpace surface) → ∀ (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : unitInterval) (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0), Cartan.SignedNormalHolderChart.JacobiAction collar normal force time operator → ∀ (heights : ℕ → collar.sections 2) (load : collar.sections 0), (∃ bound : ℝ, ∀ index, ‖heights index‖ ≤ bound) → (∀ point ∈ Cartan.Round.inSpace surface, Filter.Tendsto (fun index => collar.rep (operator (heights index)) point) Filter.atTop (nhds (collar.rep load point))) → ∃ height : collar.sections 2, operator height = load

end Cartan.Spec
