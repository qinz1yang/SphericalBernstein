import Cartan.Spec.folded_prescribed_unit_tube_readout
import Cartan.Lib.FoldedPrescribedChartReadout

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder Folded FoldedCenterPreparation FoldedPrescribedCylinderPullback
open FoldedSharpLevelCoordinates CoreSlabOrbitCoordinates BindingCayleyColumns
open FoldedPrescribedChartReadout FoldedPrescribedSignedSamples FoldedLevelRayCalculus

set_option maxHeartbeats 1500000

attribute [local irreducible] roundSection sectionSlice

private theorem read_closed_labels {moving : MovingData} {param : ℝ} {rows : BandRows}
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {target : Set (Point 6)} (closed : IsClosed target)
    (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (logq angle : ℝ)
    (interior : ∀ label ∈ Ioo (0:ℝ) (Real.pi/6),
      signedRay (sectionSlice (roundSection moving rows)) param rotation timeNeg angleNeg logq label angle ∈ target)
    {label : ℝ} (valid : label ∈ Icc (0:ℝ) (Real.pi/6)) :
    signedRay (sectionSlice (roundSection moving rows)) param rotation timeNeg angleNeg logq label angle ∈ target := by
  let points := sectionSlice (roundSection moving rows)
  let line := fun z => signedRay points param rotation timeNeg angleNeg logq z angle
  have labelMem : label ∈ SharpContinuation.labels := ⟨by linarith [valid.1,Real.pi_pos], valid.2⟩
  have smoothRows := fun band => (caps band).1
  have base : ContinuousAt (fun z : ℝ => (logq,z)) label := continuousAt_const.prodMk continuousAt_id
  have pos : ContinuousAt (points logq) label :=
    (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq labelMem).1.continuousAt.comp (f := fun z : ℝ => (logq,z)) base
  have normal : ContinuousAt (sliceNormal points logq) label :=
    (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq labelMem).1.continuousAt.comp (f := fun z : ℝ => (logq,z)) base
  have ray : ContinuousAt (fun z => parallelSlice points logq z angle) label :=
    (pos.const_smul (Real.cos angle)).add (normal.const_smul (Real.sin angle))
  have cont : ContinuousAt line label := continuousAt_const.prodMk
    (((rotate rotation).continuous.continuousAt.comp (insertMeridian.continuous.continuousAt.comp ray)).const_smul (sign angleNeg))
  have inClosure : label ∈ closure (Ioo (0:ℝ) (Real.pi/6)) := by
    rw [closure_Ioo (by linarith [Real.pi_pos] : (0:ℝ) ≠ Real.pi/6)]; exact valid
  exact (closure_minimal (image_subset_iff.mpr interior) closed) (cont.continuousWithinAt.mem_closure_image inClosure)

theorem folded_prescribed_unit_tube_readout : Cartan.Spec.folded_prescribed_unit_tube_readout := by
  intro moving dim dimension param tube rows caps sectionMap buffer force signed axis _ valueBound gradientBound bounds scale scaleBound height graph presentation field
  let points := sectionSlice sectionMap
  let target := bounded field valueBound gradientBound
  have hp : 0 < param := by
    have large : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim:ℝ) - 1)
  have smooth : ContDiff ℝ ∞ field := ambient_smooth axis signed.1 scale
  have closed : IsClosed target := bounded_closed smooth valueBound gradientBound
  have rayMem (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (logq label angle : ℝ)
      (valid : label ∈ Icc (0:ℝ) (Real.pi/6)) (small : |angle| < 1 / 2 ^ 22) :
      signedRay points param rotation timeNeg angleNeg logq label angle ∈ target :=
    read_closed_labels tube caps buffer closed rotation timeNeg angleNeg logq angle
      (fun z hz => regular_ray hp tube caps buffer axis signed bounds scaleBound rotation timeNeg angleNeg logq z angle hz small) valid
  have atNonzero (point : Point 6) (inside : point ∈ graph.tube) (unit : ‖point.2‖ = 1) (away : point.1 ≠ 0) : point ∈ target := by
    obtain ⟨logq,label,angle,rotation,valid,small,timeEq,placeEq⟩ := presentation.covers point inside unit away
    obtain ⟨timeNeg, timeReal⟩ : ∃ timeNeg : Bool, sign timeNeg * clock param logq = point.1 := by
      change |point.1| = clock param logq at timeEq
      by_cases pos : 0 ≤ point.1
      · exact ⟨false, by simp [sign,← timeEq,abs_of_nonneg pos]⟩
      · exact ⟨true, by simp [sign,← timeEq,abs_of_neg (lt_of_not_ge pos)]⟩
    have place : point.2 = rotate rotation (insertMeridian (parallelSlice points logq label angle)) := placeEq
    by_cases labelPos : 0 ≤ label
    · have result := rayMem rotation timeNeg false logq label angle ⟨labelPos,valid.2⟩ small
      simpa only [signedRay,show sign false = 1 from rfl,one_smul,timeReal,← place,Prod.mk.eta] using result
    · have mag : -label ∈ Icc (0:ℝ) (Real.pi/6) := ⟨by linarith, by linarith [valid.1]⟩
      obtain ⟨reorder,reorders⟩ := reordering
      have result := rayMem (rotation * reorder) timeNeg true logq (-label) (-angle) mag (by simpa using small)
      let vec := parallelSlice points logq (-label) (-angle)
      have mirrored : parallelSlice points logq label angle = FoldedOrbitGapReflection.mirror vec := by
        simpa only [neg_neg] using FoldedEndpointSignedGraph.parallel_reflect moving rows logq (-label) (-angle)
      change (sign timeNeg * clock param logq, sign true • rotate (rotation * reorder) (insertMeridian vec)) ∈ target at result
      rw [timeReal,← rotate_product,reorders,map_neg,show sign true = -1 from rfl,neg_one_smul,neg_neg,← mirrored,← place,Prod.mk.eta] at result
      exact result
  refine ⟨(smooth.of_le (by simp)).contDiffOn, ?_⟩
  rintro ⟨time,angular⟩ inside unit
  change (time,angular) ∈ target
  by_cases away : time = 0
  · subst time
    have limit : Tendsto (fun time : ℝ => (time,angular)) (𝓝[>] 0) (𝓝 (0,angular)) :=
      (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    apply closed.mem_of_tendsto limit
    filter_upwards [limit.eventually (graph.tube_open.mem_nhds inside), self_mem_nhdsWithin (s := Ioi (0:ℝ))] with time member pos
    exact atNonzero (time,angular) member unit (ne_of_gt pos)
  · exact atNonzero (time,angular) inside unit away

end Cartan.Proof
