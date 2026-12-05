import Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors
import Cartan.Lib.FoldedCayleyPreparedBlockGeometry
import Cartan.Lib.FoldedCayleyBlockErrorSum
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation FoldedInvariantTubeJetMetric FoldedCayleyCompactMeridian
open FoldedCayleyOrbitPair FoldedCayleyHeightBlockReadout FoldedSharpDistanceCharts

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows Cartan.angularSlice Cartan.tubeMetric

theorem folded_sharp_prepared_cayley_compact_quadratic_errors : Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors := by
  intro moving dim dimension param tube window compact error positive
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  have meridian := FoldedCayleyMeridianComparison.compact_errors dimension tube compact positive
  have orbits := FoldedCayleyRelativeGaps.fine_orbit_errors positive tube
  obtain ⟨cut,hc,stable⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  have buffers : FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) :=
    ⟨cut,hc,fun rows _ ready => stable rows (fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)⟩
  obtain ⟨cutoff,hcut,all⟩ := (meridian.and orbits).and buffers
  refine ⟨cutoff,hcut,?_⟩
  intro rows force ready actual ref logq label amplitude inWindow interior narrow coord
  obtain ⟨⟨mer,orb⟩,buffer⟩ := all rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  let pos : Triple := ![logq,label,amplitude]
  have small : |pos 2| ≤ 1/2^18 := narrow.le.trans (by norm_num)
  obtain ⟨fitM,fitH⟩ := FoldedCayleyPreparedBlockGeometry.fitted hp tube (pos := pos) interior small
  obtain ⟨actM,actH⟩ := FoldedCayleyPreparedBlockGeometry.prepared hp tube caps buffer (pos := pos) interior small
  have main := mer pos inWindow (Ioo_subset_Icc_self interior) narrow.le
  have gaps := orb logq label amplitude interior narrow.le
  let before := angularSlice moving param
  let after := sectionSlice (roundSection moving rows)
  change (∀ vec, |quadratic (tubeMetric before param (full pos)) vec - quadratic (tubeMetric after param (full pos)) vec| ≤
    error * quadratic (tubeMetric after param (full pos)) vec) ∧ (∀ vec, |quadratic (heightHessian (tubeMetric before param) (full pos)) vec -
    quadratic (heightHessian (tubeMetric after param) (full pos)) vec| ≤ error * quadratic (tubeMetric after param (full pos)) vec)
  dsimp only [before,after]; rw [fitM,actM,fitH,actH]
  constructor <;> intro vec <;> simp only [quadratic_block]
  · exact FoldedCayleyBlockErrorSum.combine error (main (read vec)).1 (fun idx => FoldedCayleyBlockErrorSum.scale_error
      (gaps idx).1 (factor idx) (vec (idx.natAdd 3)))
  · apply FoldedCayleyBlockErrorSum.combine error (main (read vec)).2
    intro idx
    have hgap := (gaps idx).2
    change |sliceGap (ray before pos) idx * sliceGap (vertical before pos) idx -
      sliceGap (ray after pos) idx * sliceGap (vertical after pos) idx| ≤ error * sliceGap (ray after pos) idx ^ 2 at hgap
    rw [mul_comm (sliceGap (ray before pos) idx) (sliceGap (vertical before pos) idx),
      mul_comm (sliceGap (ray after pos) idx) (sliceGap (vertical after pos) idx)] at hgap
    exact FoldedCayleyBlockErrorSum.scale_error hgap (factor idx) (vec (idx.natAdd 3))

end Cartan.Proof
