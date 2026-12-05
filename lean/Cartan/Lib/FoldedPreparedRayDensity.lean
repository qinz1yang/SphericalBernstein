import Cartan.Lib.FoldedSharpDistanceCharts
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.CoreSlabOrbitCoordinates

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedPreparedRayDensity

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates FoldedSharpDistanceCharts

attribute [local irreducible] roundSection sectionSlice

set_option maxHeartbeats 1600000 in
theorem unit_mem_closure {moving : MovingData} {param : ℝ} {rows : BandRows}
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection moving rows) height graph) :
    ∀ point ∈ graph.tube, ‖point.2‖ = 1 →
      point ∈ closure (regularRays param (roundSection moving rows)) := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let wall := Real.pi / 6
  let interior := Ioo (-wall) 0 ∪ Ioo 0 wall
  have wallPos : 0 < wall := by dsimp [wall]; positivity
  have nonzeroTime (time : ℝ) (angular : Vec 6) (member : (time, angular) ∈ graph.tube)
      (unit : ‖angular‖ = 1) (away : time ≠ 0) :
      (time, angular) ∈ closure (regularRays param sectionMap) := by
    obtain ⟨logq, label, offset, rotation, valid, small, clock, placed⟩ :=
      pres.covers (time, angular) member unit away
    let ray := fun arg => (time, orbitRay sectionMap rotation logq arg offset)
    change angular = orbitRay sectionMap rotation logq label offset at placed
    rw [placed]
    change ray label ∈ closure (regularRays param sectionMap)
    have fixed (family : Field (Vec 3)) (regular : ContDiffAt ℝ ∞ (Function.uncurry family) (logq, label)) :
        ContinuousAt (family logq) label := regular.continuousAt.comp (f := fun arg : ℝ => (logq, arg))
          (continuousAt_const.prodMk continuousAt_id)
    have smoothRows := fun band => (caps band).1
    have center := fixed points (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq valid).1
    have normal := fixed (sliceNormal points) (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq valid).1
    have parallel : ContinuousAt (fun arg => parallelSlice points logq arg offset) label :=
      (center.const_smul (Real.cos offset)).add (normal.const_smul (Real.sin offset))
    have rayCont : ContinuousAt ray label := by
      change ContinuousAt (fun arg => (time, CoreSlabOrbitCoordinates.lift rotation false
        (parallelSlice points logq arg offset))) label
      exact continuousAt_const.prodMk ((CoreSlabOrbitCoordinates.lift rotation false).continuous.continuousAt.comp parallel)
    have limit : label ∈ closure interior := by
      rw [show interior = Ioo (-wall) 0 ∪ Ioo 0 wall from rfl, closure_union,
        closure_Ioo (neg_lt_zero.mpr wallPos).ne, closure_Ioo wallPos.ne]
      rcases le_total label 0 with left | right
      · exact Or.inl ⟨valid.1, left⟩
      · exact Or.inr ⟨right, valid.2⟩
    refine closure_mono ?_ (rayCont.continuousWithinAt.mem_closure_image limit)
    rintro _ ⟨arg, inside, rfl⟩
    refine ⟨logq, arg, offset, rotation, ?_, small, clock, rfl⟩
    rcases inside with left | right
    · rw [abs_of_neg left.2]
      exact ⟨neg_pos.mpr left.2, neg_lt.mp left.1⟩
    · rwa [abs_of_pos right.1]
  rintro ⟨time, angular⟩ member unit
  by_cases zero : time = 0
  · subst time
    have limit : Tendsto (fun time : ℝ => (time, angular)) (𝓝[>] 0) (𝓝 (0, angular)) :=
      (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    apply isClosed_closure.mem_of_tendsto limit
    filter_upwards [limit.eventually (graph.tube_open.mem_nhds member),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with time inside positive
    exact nonzeroTime time angular inside unit (ne_of_gt positive)
  · exact nonzeroTime time angular member unit zero

end Cartan.FoldedPreparedRayDensity
