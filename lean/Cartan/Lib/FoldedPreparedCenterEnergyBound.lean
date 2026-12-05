import Cartan.Lib.FoldedSourceToAngularLoad

namespace Cartan.FoldedPreparedCenterEnergyBound

open Folded SharpContinuation FoldedCenterPreparation

theorem first_variation_bound : Spec.folded_center_first_variation_test_bound := by
  apply FoldedCenterEnergyLoad.fine_test_bound_of_integrated_load
  intro moving dim dimension param force tube cylinder
  obtain ⟨cutoff,pos,stable⟩ := (FoldedSourceEnergyIntegral.fine_budget moving dim dimension force tube).and
    ((FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube).and (FoldedBracketingCoefficients.fine dimension tube cylinder))
  refine ⟨cutoff,pos,?_⟩
  intro rows prescribed ready
  obtain ⟨budget,buffer,geometry⟩ := stable rows prescribed ready
  exact FoldedSourceToAngularLoad.of_source_budget dimension tube (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩)
    buffer geometry.regular budget

end Cartan.FoldedPreparedCenterEnergyBound
