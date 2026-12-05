import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.PresentedSlabRayFrame
import Cartan.Lib.FoldedSharpParallelRayLaws
import Cartan.Lib.CylinderAntipodalTrace

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedSignedTraceIncrementClosure

open AngularCylinder Folded FoldedCenterPreparation FoldedSharpLevelCoordinates SharpContinuation

set_option maxHeartbeats 2000000 in
theorem close_labels {data : MovingData} {rows : BandRows} {param logq time angle : ℝ}
    (tube : BufferedTube data param) (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param (roundSection data rows) height graph) {quotient : Point 6 → ℝ}
    (continuous : ContinuousOn quotient graph.tube) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (clock : |time| = stripTime param (Real.exp logq)) :
    let ray := fun label offset => (time,orbitRay (roundSection data rows) rot logq label offset)
    let trace := parallelTrace (radialDrift param) graph.distance
    (∀ label, |label| ∈ Ioo (0:ℝ) (Real.pi/6) → trace (ray label angle) = trace (ray label 0) + angle * quotient (ray label angle)) →
    ∀ label ∈ labels, trace (ray label angle) = trace (ray label 0) + angle * quotient (ray label angle) := by
  intro ray trace regular label valid
  let points := sectionSlice (roundSection data rows)
  have fixed (field : Field (Vec 3)) (reg : ContDiffAt ℝ ∞ (Function.uncurry field) (logq,label)) :
      ContinuousAt (field logq) label :=
    reg.continuousAt.comp (f := fun arg : ℝ => (logq,arg)) (continuousAt_const.prodMk continuousAt_id)
  have centerCont := fixed points (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq valid).1
  have normalCont := fixed (sliceNormal points) (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq valid).1
  have rayCont (offset : ℝ) : ContinuousAt (fun arg => ray arg offset) label := by
    have parCont : ContinuousAt (fun arg => parallelSlice points logq arg offset) label :=
      (centerCont.const_smul (Real.cos offset)).add (normalCont.const_smul (Real.sin offset))
    change ContinuousAt (fun arg => (time,PresentedSlabRayFrame.place rot (parallelSlice points logq arg offset))) label
    exact continuousAt_const.prodMk ((PresentedSlabRayFrame.place rot).continuous.continuousAt.comp parCont)
  have traceCont (offset : ℝ) (bound : |offset| < 1/2^22) : ContinuousAt (fun arg => trace (ray arg offset)) label := by
    obtain ⟨member,unit,_,_⟩ := pres.on_ray logq label valid offset bound rot time clock
    change ray label offset ∈ graph.tube at member
    change ‖(ray label offset).2‖ = 1 at unit
    have positive : 0 < length (grad graph.distance (ray label offset)) :=
      zero_lt_one.trans_le ((graph.angular_unit _ member unit) ▸ angular_le_length _)
    exact (CylinderAntipodalTrace.trace_continuous_at (graph.smooth_distance.contDiffAt
      (graph.tube_open.mem_nhds member)) positive.ne' (radialDrift param time)).comp (f := fun arg => ray arg offset) (rayCont offset)
  have quotientCont : ContinuousAt (fun arg => quotient (ray arg angle)) label :=
    (continuous.continuousAt (graph.tube_open.mem_nhds (pres.on_ray logq label valid angle small rot time clock).1)).comp (f := fun arg => ray arg angle) (rayCont angle)
  let wall := Real.pi / 6
  have positive : 0 < wall := by dsimp [wall]; positivity
  let regularSet := Ioo (-wall) 0 ∪ Ioo 0 wall
  have limit : label ∈ closure regularSet := by
    rw [show regularSet = Ioo (-wall) 0 ∪ Ioo 0 wall from rfl,closure_union,closure_Ioo (neg_lt_zero.mpr positive).ne,closure_Ioo positive.ne]
    rcases le_total label 0 with hn | hp
    · exact Or.inl ⟨valid.1,hn⟩
    · exact Or.inr ⟨hp,valid.2⟩
  have equalOn (arg : ℝ) (inside : arg ∈ regularSet) := regular arg (by
    rcases inside with hn | hp
    · rw [abs_of_neg hn.2]; exact ⟨neg_pos.mpr hn.2,neg_lt.mp hn.1⟩
    · rwa [abs_of_pos hp.1])
  have left := (traceCont angle small).continuousWithinAt (s := regularSet)
  have scalar : ContinuousAt (fun _ : ℝ => angle) label := continuousAt_const
  have right := ((traceCont 0 (by norm_num)).add (scalar.mul quotientCont)).continuousWithinAt (s := regularSet)
  exact le_antisymm (ContinuousWithinAt.closure_le limit left right fun arg ha => (equalOn arg ha).le)
    (ContinuousWithinAt.closure_le limit right left fun arg ha => (equalOn arg ha).ge)

end Cartan.FoldedSignedTraceIncrementClosure
