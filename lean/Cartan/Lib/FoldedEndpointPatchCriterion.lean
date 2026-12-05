import Cartan.Lib.FoldedEndpointChamberReduction
import Cartan.Lib.FoldedEndpointGraphChart
import Cartan.Lib.FoldedEndpointSideExchange
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedEndpointPatchCriterion

open Folded SharpContinuation RoundIsometricPatchTrace FoldedCenterPreparation

theorem minimal_of_chamber {data : MovingData} {dim : ℕ} [NeZero dim] (hd : 1 < dim)
    (tube : BufferedTube data (parameter dim)) {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height force map}
    (solution : Solution dim (roundSection data rows) force 1 map height)
    (tested : ∀ beta label, interior beta label →
      ZeroAt (dim+4) (Round.inSpace (range map))
        (meridianPoint (PhysicalSectionRealization.sectionAxis dim)
          (physicalAngularGraph (parameter dim) (roundSection data rows) height beta label))) :
    Round.Minimal (dim+4) (Round.inSpace (range map)) := by
  let physical := physicalAngularGraph (parameter dim) (roundSection data rows) height
  have positive : 0 < parameter dim := by
    have large : (1 : ℝ) < dim := by exact_mod_cast hd
    exact div_pos (by norm_num) (sub_pos.mpr large)
  have image : range map = closure (FoldedEndpointOrbitClosure.samples dim physical) := solution.image
  rw [image] at tested ⊢
  apply FoldedEndpointChamberReduction.minimal_of_positive_meridian physical _ _
    (FoldedEndpointSignedGraph.graph_reflect data rows _ solution.odd) tested
  · intro beta hb label hl
    exact FoldedEndpointGraphChart.unit_sample positive tube regular buffer height hb hl
  · intro beta hb
    exact FoldedEndpointGraphChart.continuous_label positive tube regular buffer solution.continuousHeight hb

end Cartan.FoldedEndpointPatchCriterion
