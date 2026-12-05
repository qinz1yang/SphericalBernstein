import Cartan.Spec.cartan_binding_signed_weyl_cutoff
import Cartan.Lib.BindingWeylPlaneCutoff
import Cartan.Lib.BindingSignedSectionLift

namespace Cartan.Proof

theorem cartan_binding_signed_weyl_cutoff : Cartan.Spec.cartan_binding_signed_weyl_cutoff := by
  intro dim dimension radius positive field signed
  obtain ⟨extended, smooth, walls, odd, agrees⟩ := BindingWeylPlaneCutoff.globalize positive signed
  obtain ⟨core, force, trace⟩ := BindingSignedSectionLift.exists_signed_force dimension smooth walls odd
  refine ⟨core, force, radius / 3, by positivity, ?_⟩
  intro axis unit sample inside
  exact (trace axis unit sample).trans (agrees _ inside)

end Cartan.Proof
