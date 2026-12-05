import Cartan.Spec.cartan_physical_distance_gated_area_functional
import Cartan.Lib.PhysicalMeridianRayRank
import Cartan.Lib.PhysicalGraphJetVariation

noncomputable section

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceJetFields PhysicalChamberForms PhysicalMeridianRayRank
open PhysicalAreaJetDensity PhysicalGraphJetVariation

theorem cartan_physical_distance_gated_area_functional : Cartan.Spec.cartan_physical_distance_gated_area_functional := by
  intro dim center normal small tube bounds test testSigned
  let : NeZero dim := ⟨by rcases small with h | h <;> omega⟩
  obtain ⟨data⟩ := exists_chamberRay tube bounds
  let testJet := ofHeight test testSigned.regular
  refine ⟨fun field => calibration dim * (partVariation data true testJet field - partVariation data false testJet field),
    continuous_const.mul ((continuous_partVariation data true testJet).sub (continuous_partVariation data false testJet)), ?_⟩
  intro height signed gated
  let field := ofHeight height signed.regular
  have short (site) : |(field (data.sample site)).1| ≤ 1 / 1024 := by
    change |height (data.sample site)| ≤ 1 / 1024
    linarith [gated.1 _ (data.sample_mem site)]
  have derivative := ((hasDerivAt_partArea data true testJet field short).sub
    (hasDerivAt_partArea data false testJet field short)).const_mul (calibration dim)
  apply derivative.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun step => by
    change graphArea dim center (height + step • test) = calibration dim *
      (partArea data true (field + step • testJet) - partArea data false (field + step • testJet))
    rw [graphArea_eq data (height := height + step • test) (signed.regular.add (testSigned.regular.const_smul step)),
      ofHeight_add_smul signed.regular testSigned.regular step]

end Cartan.Proof
