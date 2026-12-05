import Cartan.Spec.cartan_equator_meridian_profile_trace
import Cartan.Lib.EquatorMeridianRestriction

namespace Cartan.Proof

open EquatorChamber EquatorMeridianRestriction

theorem cartan_equator_meridian_profile_trace : Cartan.Spec.cartan_equator_meridian_profile_trace := by
  intro dim hdim speed htest
  obtain ⟨smooth, _, invariant, odd⟩ := htest
  have positiveDim : 1 ≤ dim := by omega
  constructor
  · exact (smoothAlong_comp smooth (meridian_smooth dim)
      (fun pos => meridian_mem positiveDim pos.1 pos.2)).of_le (by simp)
  · intro beta
    change speed (meridianPoint dim beta 0) = 0
    have member := meridian_mem positiveDim beta 0
    obtain ⟨rotation, orthogonal, rotates⟩ := seam_reflection_orbit dim beta
    have equal := invariant rotation orthogonal _ member
    rw [rotates, odd _ member] at equal
    linarith

end Cartan.Proof
