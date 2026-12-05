import Cartan.Lib.FoldedPrescribedChartReadout
import Cartan.Lib.FoldedSharpParallelRayLaws
import Cartan.Lib.TubeLevelLabelReflection
import Cartan.Lib.PresentedRegularRayBounds

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.RegularTubeLevelReadout

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates FoldedSharpParallelRayLaws
open CoreSlabOrbitCoordinates BindingCayleyColumns FoldedPrescribedCayleyChart FoldedPrescribedChartReadout
open FoldedPrescribedSignedSamples FoldedLevelRayCalculus

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
attribute [local irreducible] roundSection sectionSlice

abbrev RayLevel (points : Field (Vec 3)) (param time label angle : ℝ) :=
  tubeLevel points param (center time label angle)

theorem signed_sample {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    {height : Field ℝ} {graph : LevelGraph 6} (pres : Presentation param (roundSection moving rows) height graph)
    {field : Point 6 → ℝ} (law : LevelOnRegularRays param (roundSection moving rows) field)
    (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (time label angle : ℝ)
    (inside : label ∈ Ioo (0:ℝ) (Real.pi/6)) (small : |angle| < 1/2^22) :
    let points := sectionSlice (roundSection moving rows)
    let point := signedRay points param rotation timeNeg angleNeg time label angle
    point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ field point = RayLevel points param time label angle := by
  intro points point
  let clockValue := sign timeNeg * clock param time
  have clockEq : |clockValue| = stripTime param (Real.exp time) := by
    change |sign timeNeg * clock param time| = clock param time
    cases timeNeg <;> simp [sign,abs_of_pos (clock_pos hp time)]
  have along (rot : FoldedBindingDisk.Rotation) (label' angle' : ℝ)
      (regular : |label'| ∈ Ioo (0:ℝ) (Real.pi/6)) (short : |angle'| < 1/2^22)
      (place : point = (clockValue,orbitRay (roundSection moving rows) rot time label' angle'))
      (value : RayLevel points param time label' angle' = RayLevel points param time label angle) :
      point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ field point = RayLevel points param time label angle := by
    have valid := abs_lt.mp regular.2
    have listed : label' ∈ SharpContinuation.labels := ⟨valid.1.le,valid.2.le⟩
    have sample := pres.on_ray time label' listed angle' short rot clockValue clockEq
    rw [place]
    exact ⟨sample.1,sample.2.1,(law _ _ regular _ short _ _ clockEq).trans value⟩
  have hl : |label| ∈ Ioo (0:ℝ) (Real.pi / 6) := by rwa [abs_of_pos inside.1]
  cases angleNeg with
  | false =>
    apply along rotation label angle hl small _ rfl
    simp only [point,signedRay,show sign false = 1 from rfl,one_smul]; rfl
  | true =>
    obtain ⟨reorder,reorders⟩ := reordering
    apply along (rotation * reorder⁻¹) (-label) (-angle) (by rwa [abs_neg]) (by rwa [abs_neg]) _
      (TubeLevelLabelReflection.level_eq (FoldedEndpointSignedGraph.slice_reflect moving rows) param time label angle)
    refine Prod.ext ?_ ?_
    · rfl
    let vec := parallelSlice points time label angle
    change sign true • rotate rotation (insertMeridian vec) =
      rotate (rotation * reorder⁻¹) (insertMeridian (parallelSlice points time (-label) (-angle)))
    rw [FoldedEndpointSignedGraph.parallel_reflect,show sign true = -1 from rfl,neg_one_smul]
    calc
      _ = -rotate ((rotation * reorder⁻¹) * reorder) (insertMeridian vec) := by rw [inv_mul_cancel_right]
      _ = _ := by rw [← rotate_product,reorders,map_neg,neg_neg]

theorem signed_bounds {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection moving rows) height graph) {field : Point 6 → ℝ}
    (cont : ContDiffOn ℝ 1 field graph.tube) (law : LevelOnRegularRays param (roundSection moving rows) field)
    {scalarBound gradientBound : ℝ} (bounds : FoldedPrescribedCylinderPullback.ChartJetBounds param
      (roundSection moving rows) (RayLevel (sectionSlice (roundSection moving rows)) param) scalarBound gradientBound)
    (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (time label angle : ℝ)
    (inside : label ∈ Ioo (0:ℝ) (Real.pi/6)) (small : |angle| < 1/2^22) :
    let point := signedRay (sectionSlice (roundSection moving rows)) param rotation timeNeg angleNeg time label angle
    |field point| ≤ scalarBound ∧ length (grad field point) ≤ gradientBound := by
  let points := sectionSlice (roundSection moving rows)
  let site := center time label angle
  let source := signedChart points param rotation timeNeg angleNeg
  have spatial := spatial_diff (points := points) (angle := angle)
    ((FoldedEndpointAngularFrame.log_slice tube (fun band => (caps band).1) buffer time (interior_label inside)).1.differentiableAt (by simp))
    ((FoldedEndpointAngularFrame.log_normal tube (fun band => (caps band).1) buffer time (interior_label inside)).1.differentiableAt (by simp))
  have timeDiff : DifferentiableAt ℝ (fun coord : Coords 6 => clock param (coord 0)) site :=
    (clock_rate hp time).differentiableAt.comp (f := fun coord : Coords 6 => coord 0) site (differentiableAt_apply 0 site)
  have sourceDiff : DifferentiableAt ℝ source site := (timeDiff.const_mul (sign timeNeg)).prodMk
    (((rotate rotation).differentiableAt.comp site spatial).const_smul (sign angleNeg))
  have placed (coord : Coords 6) : source coord = signedRay points param (rotation * rotationAt coord)
      timeNeg angleNeg (coord 0) (coord 1) (coord 2) := by
    dsimp only [source,signedChart,signedRay]; rw [chart_rotated,rotate_product]
  have reads : ∀ᶠ coord in 𝓝 site, source coord ∈ graph.tube ∧ ‖(source coord).2‖ = 1 ∧
      field (source coord) = tubeLevel points param coord := by
    filter_upwards [(continuous_apply (1:Fin 6)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside),
      (continuous_apply (2:Fin 6)).continuousAt.abs.eventually_lt continuousAt_const small] with coord hl ha
    rw [placed]
    exact signed_sample hp pres law _ _ _ _ _ _ hl ha
  have sampleEq : source site = signedRay points param rotation timeNeg angleNeg time label angle := by
    dsimp only [source,signedChart,site,signedRay]; rw [chart_center]; rfl
  have diff := (cont.contDiffAt (graph.tube_open.mem_nhds reads.self_of_nhds.1)).differentiableAt (by decide)
  have lengthEq := UnitCylinderChartCometric.scaled_readout (model := tubeLevel points param) (factor := 1)
    sourceDiff (reads.mono fun _ h => h.2.1) diff (chart_metric hp spatial rotation timeNeg angleNeg)
    (metric_positive hp tube caps buffer time label angle inside (small.le.trans (by norm_num)))
    (reads.mono fun _ h => h.2.2.trans (one_mul _).symm)
  dsimp only
  rw [← sampleEq,reads.self_of_nhds.2.2,lengthEq,abs_one,one_mul]
  exact bounds time label angle inside small

theorem all_points {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection moving rows) height graph) {field : Point 6 → ℝ}
    (cont : ContDiffOn ℝ 1 field graph.tube) (law : LevelOnRegularRays param (roundSection moving rows) field)
    {scalarBound gradientBound : ℝ} (bounds : FoldedPrescribedCylinderPullback.ChartJetBounds param
      (roundSection moving rows) (RayLevel (sectionSlice (roundSection moving rows)) param) scalarBound gradientBound) :
    ∀ point ∈ graph.tube, ‖point.2‖ = 1 → |field point| ≤ scalarBound ∧ length (grad field point) ≤ gradientBound := by
  let points := sectionSlice (roundSection moving rows)
  let excess := fun point => max (|field point| - scalarBound) (length (grad field point) - gradientBound)
  have contExcess : ContinuousOn excess graph.tube := by
    intro point mem
    have value := cont.continuousOn point mem
    have slope := PresentedRegularRayBounds.gradient_length_continuousAt
      (cont.contDiffAt (graph.tube_open.mem_nhds mem))
    exact (value.abs.sub continuousWithinAt_const).sup (slope.continuousWithinAt.sub continuousWithinAt_const)
  have signed (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (time label angle : ℝ)
      (inside : label ∈ Ioo (0:ℝ) (Real.pi/6)) (small : |angle| < 1/2^22) :
      excess (signedRay points param rotation timeNeg angleNeg time label angle) ≤ 0 := by
    have h := signed_bounds hp tube caps buffer pres cont law bounds rotation timeNeg angleNeg time label angle inside small
    exact max_le (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)
  have regular (time label : ℝ) (valid : label ∈ PresentedRegularRayBounds.regularLabels) (angle : ℝ)
      (small : |angle| < 1/2^22) (rotation : FoldedBindingDisk.Rotation) (clockValue : ℝ)
      (clockEq : |clockValue| = stripTime param (Real.exp time)) :
      excess (clockValue,orbitRay (roundSection moving rows) rotation time label angle) ≤ 0 := by
    change |label| ∈ Ioo (0:ℝ) (Real.pi/6) at valid
    obtain ⟨timeNeg, timeReal⟩ : ∃ flag : Bool, sign flag * clock param time = clockValue := by
      change |clockValue| = clock param time at clockEq
      by_cases pos : 0 ≤ clockValue
      · exact ⟨false, by simp [sign,← clockEq,abs_of_nonneg pos]⟩
      · exact ⟨true, by simp [sign,← clockEq,abs_of_neg (lt_of_not_ge pos)]⟩
    change excess (clockValue,rotate rotation (insertMeridian (parallelSlice points time label angle))) ≤ 0
    rcases le_or_gt 0 label with pos | neg
    · rw [abs_of_nonneg pos] at valid
      simpa only [signedRay,show sign false = 1 from rfl,one_smul,timeReal] using signed rotation timeNeg false time label angle valid small
    · rw [abs_of_neg neg] at valid
      obtain ⟨reorder,reorders⟩ := reordering
      have result := signed (rotation * reorder) timeNeg true time (-label) (-angle) valid (by rwa [abs_neg])
      have mirrored : parallelSlice points time label angle = FoldedOrbitGapReflection.mirror (parallelSlice points time (-label) (-angle)) := by
        simpa only [neg_neg] using FoldedEndpointSignedGraph.parallel_reflect moving rows time (-label) (-angle)
      simpa only [signedRay,timeReal,← rotate_product,reorders,map_neg,show sign true = -1 from rfl,neg_one_smul,neg_neg,← mirrored] using result
  intro point member unit
  have h := PresentedRegularRayBounds.extend pres contExcess (PresentedRegularRayBounds.orbit_continuousAt buffer) regular point member unit
  exact ⟨sub_nonpos.mp (max_le_iff.mp h).1,sub_nonpos.mp (max_le_iff.mp h).2⟩

end Cartan.RegularTubeLevelReadout
