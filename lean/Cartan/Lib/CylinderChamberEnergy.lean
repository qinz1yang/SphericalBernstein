import Cartan.Lib.MovingWindowForms

noncomputable section

open MeasureTheory Set

namespace Cartan.CylinderChamberEnergy

def jetSize (param : ℝ) (test : MovingWindowForms.lipschitzTests) : ℝ :=
  let field : Field ℝ := fun radial label => test.val (radial, label)
  Real.sqrt (∫ radial : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6),
    MovingWindowForms.radialMass param radial * Real.cos (3 * label) *
      ((field radial label) ^ 2 + (timeRate param radial * derivAxis 0 field radial label) ^ 2 +
        (derivAxis 1 field radial label) ^ 2))

theorem chamberTests_le_lipschitzTests : Folded.chamberTests ≤ MovingWindowForms.lipschitzTests := by
  apply Submodule.span_le.mpr
  intro test htest
  obtain ⟨smooth, compact, support⟩ := htest
  apply Submodule.subset_span
  refine ⟨ContDiff.lipschitzWith_of_hasCompactSupport compact smooth (by simp), compact, ?_⟩
  intro radial
  by_contra nonzero
  have mem : (radial, (0 : ℝ)) ∈ tsupport test :=
    subset_closure (show (radial, (0 : ℝ)) ∈ Function.support test from nonzero)
  exact (lt_irrefl (0 : ℝ)) (support mem).2.1

def inclusion : Folded.chamberTests →ₗ[ℝ] MovingWindowForms.lipschitzTests :=
  Submodule.inclusion chamberTests_le_lipschitzTests

theorem shiftedIntegral_eq_three_mul (moving : MovingData) (param shift : ℝ)
    (test : Folded.chamberTests) : Folded.shiftedIntegral moving param shift test =
      3 * MovingWindowForms.lipschitzValue moving param shift (inclusion test) := by
  simp only [Folded.shiftedIntegral, MovingWindowForms.lipschitzValue, MovingWindowForms.sliceValue,
    MovingWindowForms.radialMass, inclusion, Submodule.coe_inclusion]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with radial
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro label _
  ac_rfl

end Cartan.CylinderChamberEnergy
