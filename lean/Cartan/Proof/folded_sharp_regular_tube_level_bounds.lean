import Cartan.Spec.folded_sharp_regular_tube_level_bounds
import Cartan.Lib.PreparedRegularTubeLevelJets
import Cartan.Lib.RegularTubeLevelReadout

namespace Cartan.Proof

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.sectionSlice

theorem folded_sharp_regular_tube_level_bounds : Cartan.Spec.folded_sharp_regular_tube_level_bounds := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff,positive,prepared⟩ := PreparedRegularTubeLevelJets.prepared moving dim dimension tube cylinder
  refine ⟨cutoff,positive,?_⟩
  intro rows force ready sectionMap height graph pres field smooth law
  obtain ⟨buffer,estimates⟩ := prepared rows force ready
  have caps : FoldedCenterPreparation.SmoothCapRows (Folded.fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have chart : FoldedPrescribedCylinderPullback.ChartJetBounds param sectionMap
      (RegularTubeLevelReadout.RayLevel (Folded.sectionSlice sectionMap) param) 97 24001 :=
    fun time label angle => estimates ![time,label,angle]
  exact RegularTubeLevelReadout.all_points (param := param) (moving := moving) (rows := rows)
    (FoldedBracketingCoefficients.parameters dimension).1 tube caps buffer pres smooth law chart

end Cartan.Proof
