import Cartan.Lib.CylinderLiftDefining
import Cartan.Lib.PhysicalDistancePrincipalJetControl

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Cartan.CayleyHeightCometric

theorem inverse_height_le {points : Field (Vec 3)} {param : ℝ} {coord : Coords 6}
    {normal : Vec 6} {speed : ℝ} (unit : ⟪normal, normal⟫_ℝ = 1)
    (pairings : ∀ index, ⟪coordinateDeriv (tubeChart points) coord index, normal⟫_ℝ +
      (if index = 0 then (timeRate param (coord 0))⁻¹ else 0) * (-speed) =
        (Pi.single 2 1 : Coords 6) index) :
    (tubeMetric points param coord)⁻¹ 2 2 ≤ 1 + speed ^ 2 := by
  let clock (index : Fin 6) := if index = 0 then (timeRate param (coord 0))⁻¹ else 0
  let columns (index : Fin 6) := Round.appendReal (coordinateDeriv (tubeChart points) coord index) (clock index)
  let dual := Round.appendReal normal (-speed)
  have metric : gram ℝ columns = tubeMetric points param coord := by
    ext row col
    simp only [gram_apply, columns, Cylinder.inner_appendReal, tubeMetric, of_apply]
    congr 1
    by_cases first : row = 0 <;> by_cases second : col = 0 <;>
      simp [clock, first, second, sq]
  have reads : (fun index => innerSL ℝ dual (columns index)) = (Pi.single 2 1 : Coords 6) := by
    funext index
    rw [innerSL_apply_apply, real_inner_comm (columns index) dual, Cylinder.inner_appendReal]
    exact pairings index
  have size : ‖innerSL ℝ dual‖ ^ 2 = 1 + speed ^ 2 := by
    rw [innerSL_apply_norm, ← real_inner_self_eq_norm_sq, Cylinder.inner_appendReal, unit]
    ring
  have bound := PhysicalDistancePrincipalJetControl.gram_dual_bound columns (innerSL ℝ dual)
  rw [metric, reads, size] at bound
  simpa [quadratic] using bound

end Cartan.CayleyHeightCometric
