import Cartan.Proof.cartan_physical_distance_fiber_coordinates
import Cartan.Lib.GatedPhysicalFiberBounds
import Cartan.Lib.PhysicalDistanceSectionNormal

noncomputable section

namespace Cartan.PhysicalSlopeGateMeridian

open PhysicalChamberForms PhysicalDistanceHomotopy PhysicalDistanceMassForms

theorem uniform_weighted_partials {dim : ℕ} {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (dimension : dim = 4 ∨ dim = 6)
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ height : Height dim, SignedC2 dim center height →
      Gate dim center height (1 / 2000) → ∀ beta label, interior beta label →
        let scalar := sectionHeight dim center height
        |derivAxis 0 scalar beta label| ≤ cap ∧
        |derivAxis 1 scalar beta label| ≤ cap * Real.sin beta := by
  letI : NeZero dim := ⟨by omega⟩
  obtain ⟨model, agrees⟩ := Proof.cartan_physical_distance_fiber_coordinates dim center normal dimension tube bounds
  obtain ⟨lower, upper, positive, _, compare⟩ := bounds.comparison
  let cap := Real.sqrt (4 / lower)
  refine ⟨cap, Real.sqrt_nonneg _, ?_⟩
  intro height signed gate beta label inside
  let slope := sectionJet dim center height beta label
  let jet := model.jet center height beta label
  have small : |jet.1| ≤ 1 / 320000 := by
    have estimate := gate.1 _ (PhysicalDistanceSectionNormal.section_data tube inside).1
    change 160 * |jet.1| ≤ 1 / 2000 at estimate
    linarith
  obtain ⟨potential, _, metric, graph⟩ := agrees beta label inside
  have short : |jet.1| ≤ 1 / 100000 := small.trans (by norm_num)
  have gauge := (graph (⟨height, signed⟩ : SignedHeight dim center) short).2
  have potBound := (bounds.curvature beta label inside).2.1
  have fiberBound := potential.le.trans (potBound.trans (by split <;> norm_num : _ ≤ (4393 : ℝ)))
  have energy := (GatedPhysicalFiberBounds.gated_bounds (jet := jet) fiberBound small
    (gauge.ge.trans (gate.2 beta label inside))).2.2
  have equality : ‖jet.2‖ ^ 2 = quadratic (geometry dim center beta label).metric⁻¹ slope := metric _
  have cmp := ((compare beta label inside).2.2 slope).1
  have square : slope 0 ^ 2 + (slope 1 / Real.sin beta) ^ 2 ≤ 4 / lower := by
    apply (le_div_iff₀ positive).2
    rw [mul_comm]
    exact cmp.trans (equality.ge.trans energy)
  have rad : |slope 0| ≤ cap := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (slope 1 / Real.sin beta)])
  have ang : |slope 1 / Real.sin beta| ≤ cap := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (slope 0)])
  have sine := Real.sin_pos_of_pos_of_lt_pi inside.1.1 (by linarith [inside.1.2, Real.pi_pos])
  rw [abs_div, abs_of_pos sine] at ang
  exact ⟨rad, (div_le_iff₀ sine).mp ang⟩

end Cartan.PhysicalSlopeGateMeridian
