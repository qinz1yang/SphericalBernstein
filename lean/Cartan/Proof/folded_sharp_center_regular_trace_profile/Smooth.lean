import Cartan.Lib.FoldedClosedPhysicalTrace
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedSpliceRadius
import Cartan.Lib.FoldedSlabTraceCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.SharpRegularCenterProfile

open Folded FoldedCenterPreparation FoldedPhysicalParallelCoordinates FoldedClosedPhysicalTrace
open FoldedSignedAxialSlice FoldedSquareInverse FoldedSlabTraceCoordinates

set_option maxHeartbeats 1200000

private theorem clock_beta {moving : MovingData} {param : ℝ} {rows : BandRows}
    (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time label : ℝ) :
    sourceBetaSigned moving rows (timeAxis time) label = sectionBeta (roundSection moving rows) time label := by
  have branch := sourceBeta_branch tube rows cap buffer ((timeAxis_sq time).trans_lt (logSquare_mem time).2) label
  dsimp only at branch
  rw [ite_eq_left (show 0 ≤ timeAxis time from Real.sqrt_nonneg _)] at branch
  rw [branch, FoldedCompactAxialInverse.source, timeAxis_sq]
  rfl

attribute [local irreducible] roundSection sectionSlice sectionBeta closedTrace

theorem smooth_at {moving : MovingData} {param : ℝ} {rows : BandRows} (dim : ℕ)
    (positive : 0 < param) (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    ContDiffAt ℝ ∞ (uncurry (weightedCenter dim param (roundSection moving rows))) (time, label) := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let site := (time, label)
  let coord := fun arg : ℝ × ℝ => (timeAxis arg.1, arg.2)
  have coordReg : ContDiffAt ℝ ∞ coord site := by
    change ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => (√(Real.exp (2 * arg.1) / (1 + Real.exp (2 * arg.1))), arg.2)) site
    fun_prop (disch := positivity)
  have trace := (closedTrace_smooth positive tube rows cap buffer dim (point := coord site)
    ((timeAxis_sq time).trans_lt (logSquare_mem time).2) (Ioo_subset_Icc_self inside)).comp site coordReg
  have valid : label ∈ SharpContinuation.labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have smoothRows := fun band => (cap band).1
  have slice := (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer time valid).1
  have normal := (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer time valid).1
  have rate : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => timeRate param arg.1) site := by
    unfold timeRate
    fun_prop (disch := positivity)
  have speed : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).speed) site :=
    (rate.smul (FoldedRoundSectionRegularity.partial_smooth slice 0)).inner ℝ normal
  have factor : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => √(1 + (measureSlice points param arg.1 arg.2).speed ^ 2)) site :=
    (contDiffAt_const.add (speed.pow 2)).sqrt (show 1 + (measureSlice points param time label).speed ^ 2 ≠ 0 by positivity)
  have radius : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => √(param / (param + Real.exp (2 * arg.1)))) site := by
    fun_prop (disch := positivity)
  apply ContDiffAt.congr_of_eventuallyEq ((factor.mul radius).mul trace)
  have labelNear : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, arg.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)
  filter_upwards [labelNear] with arg good
  have traceEq := closedTrace_eq positive tube rows cap buffer dim (axis := timeAxis arg.1) (label := arg.2)
    ((timeAxis_sq arg.1).trans_lt (logSquare_mem arg.1).2) (Real.sqrt_pos.mpr (logSquare_mem arg.1).1).ne' good.2.ne
  rw [clock_beta tube cap buffer] at traceEq
  change √(1 + (measureSlice points param arg.1 arg.2).speed ^ 2) *
    √(1 - (dilatedSection param sectionMap (sectionBeta sectionMap arg.1 arg.2) arg.2 2) ^ 2) * _ = _
  rw [FoldedSpliceRadius.center_radius moving positive tube rows buffer arg.1 (Ioo_subset_Icc_self good)]
  exact congrArg (fun curvature => √(1 + (measureSlice points param arg.1 arg.2).speed ^ 2) *
    √(param / (param + Real.exp (2 * arg.1))) * curvature) traceEq.symm

end Cartan.SharpRegularCenterProfile
