import Cartan.Spec.cartan_physical_distance_gated_area_functional
import Cartan.Spec.cartan_physical_distance_chamber_jet_representation
import Cartan.Spec.cartan_physical_distance_meridian_jet_rank
import Cartan.Spec.cartan_physical_distance_fiber_density_estimates
import Cartan.Spec.cartan_physical_distance_chamber_variation_continuous
import Cartan.Spec.cartan_physical_distance_chamber_integral_deriv

namespace Cartan.Glue

theorem cartan_physical_distance_gated_area_functional :
    Cartan.Spec.cartan_physical_distance_chamber_jet_representation →
    Cartan.Spec.cartan_physical_distance_meridian_jet_rank →
    Cartan.Spec.cartan_physical_distance_fiber_density_estimates →
    Cartan.Spec.cartan_physical_distance_chamber_variation_continuous →
    Cartan.Spec.cartan_physical_distance_chamber_integral_deriv →
    Cartan.Spec.cartan_physical_distance_gated_area_functional := by
  intro representation rank estimates continuousVariation integralDeriv
  intro dim center normal dimension tube bounds test signedTest
  obtain ⟨regularSection, footMem, areaEq⟩ := representation dim center normal dimension tube
  have controlled := estimates dim center regularSection (rank dim center normal dimension tube)
  let testJet := PhysicalDistanceJetFields.ofHeight test signedTest.regular
  refine ⟨PhysicalDistanceChamberVariation.variationIntegral dim center testJet,
    continuousVariation dim center regularSection controlled testJet, ?_⟩
  intro height signedHeight gate
  let heightJet := PhysicalDistanceJetFields.ofHeight height signedHeight.regular
  have heightBound : ∀ label ∈ PhysicalChamberForms.chamber,
      |(heightJet (PhysicalDistanceChamberVariation.foot dim center label)).1| ≤ 1 / 320000 := by
    intro label labelMem
    have bound := gate.1 _ (footMem label labelMem)
    change |height _| ≤ _
    linarith
  have pathEq : (fun step : ℝ => PhysicalDistanceHomotopy.graphArea dim center (height + step • test)) =
      fun step : ℝ => PhysicalDistanceChamberVariation.graphIntegral dim center
        (heightJet + step • testJet) := by
    funext step
    have regular : ContDiff ℝ 2 (height + step • test) :=
      signedHeight.regular.add (signedTest.regular.const_smul step)
    rw [areaEq _ regular]
    congr 1
    ext point
    · rfl
    · have heightDiff := (signedHeight.regular.differentiable (by decide) point)
      have testDiff := (signedTest.regular.differentiable (by decide) point)
      simp [heightJet, testJet, PhysicalDistanceJetFields.ofHeight,
        fderiv_add heightDiff (testDiff.const_smul step), fderiv_const_smul_field]
  rw [pathEq]
  exact integralDeriv dim center regularSection controlled heightJet testJet heightBound

end Cartan.Glue
