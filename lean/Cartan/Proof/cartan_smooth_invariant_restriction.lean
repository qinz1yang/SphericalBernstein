import Cartan.Spec.cartan_smooth_invariant_restriction
import Cartan.Lib.PolarSectionReordering

namespace Cartan.Proof

open Cartan.Polar

theorem cartan_smooth_invariant_restriction : Cartan.Spec.cartan_smooth_invariant_restriction := by
  intro dim _ restricted
  rintro ⟨field, hsmooth, hinvariant, hrestrict⟩
  constructor
  · have heq : field ∘ sectionPoint dim = restricted := funext hrestrict
    rw [← heq]
    exact hsmooth.comp (contDiff_sectionPoint dim)
  · intro coord perm sign hsign
    obtain ⟨rotation, orthogonal, hact⟩ := sameOrbit_sectionPoint_reorder dim coord perm sign hsign
    rw [← hrestrict, ← hact, hinvariant, hrestrict]

end Cartan.Proof
