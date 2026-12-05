import Cartan.Spec.folded_sharp_presented_regular_rays_dense
import Cartan.Lib.FoldedPreparedRayDensity
import Cartan.Lib.FoldedPrescribedEnergyTests

namespace Cartan.Proof

theorem folded_sharp_presented_regular_rays_dense : Cartan.Spec.folded_sharp_presented_regular_rays_dense := by
  intro moving dim dimension param tube
  obtain ⟨cutoff, positive, buffered⟩ :=
    FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap height graph presentation
  have caps : FoldedCenterPreparation.SmoothCapRows (Folded.fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  exact FoldedPreparedRayDensity.unit_mem_closure tube caps (buffered rows force ready) presentation

end Cartan.Proof
