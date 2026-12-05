import Cartan.Lib.FoldedCoreSlabModel
import Cartan.Proof.angular_level_local_maximum_test
import Cartan.Proof.angular_quadratic_contact_trace_bound
import Cartan.Spec.compact_signed_strip_quadratic_comparison

noncomputable section

namespace Cartan.FoldedCoreSlab

open AngularCylinder FoldedSharpStripEstimates Set

private theorem radius_timeAt {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    radialVariable param (timeAt param logq) = Real.exp logq := by
  simp only [radialVariable, timeAt, stripTime, if_neg positive.ne', Real.sinh_arsinh]
  field_simp [Real.sqrt_ne_zero'.mpr positive]

private theorem contact_on_buffer {param : ℝ} (nonnegative : 0 ≤ param) {graph : LevelGraph 6}
    {point : Point 6} (member : point ∈ bufferCarrier param graph)
    (oriented : graph.positivePairing point) (slope : graph.slope point ≤ 1 / 16)
    (speed : length (grad graph.distance point) ≤ 1301 / 1000)
    (curvature : hessianBound graph.distance point (1201 / 100))
    (parallel : |parallelTrace (radialDrift param) graph.distance point| ≤
      1 / 2 ^ 30 + 97 * |graph.distance point|)
    (prescribed : |weightedMean (radialDrift param) graph.defining point| ≤ 1 / 2 ^ 30)
    {center sign scale : ℝ} (window : |point.1 - center| ≤ 1 / 128)
    (signed : |sign| = 1) (scalePos : 0 < scale)
    (maximum : IsLocalMaxOn (stripQuadraticTest graph.distance center sign scale) graph.carrier point) :
    (3 / 10) * scale ≤ 3 * (1 / 2 ^ 30) + 97 * |graph.distance point| := by
  have smooth : ContDiffAt ℝ 2 graph.distance point :=
    (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member.1.1)).of_le (by decide)
  have testSmooth : ContDiffAt ℝ 2 (stripQuadraticTest graph.distance center sign scale) point :=
    (contDiffAt_const.mul smooth).add
      (contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).pow 2))
  obtain ⟨critical, nonpos⟩ := Proof.angular_level_local_maximum_test 6 (by decide) graph _
    (radialDrift param) point member.1 oriented testSmooth maximum
  have contact := Proof.angular_quadratic_contact_trace_bound 6 (by decide) graph point
    (radialDrift param) (1301 / 1000) (1201 / 100) (1 / 2 ^ 30) center (1 / 128) sign scale
    member.1 oriented slope speed curvature prescribed (radialDrift_buffer_le nonnegative member.2)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) window signed scalePos critical nonpos
  have response : (3 / 10 : ℝ) ≤ stripResponse (1301 / 1000) (1201 / 100) (1 / 128) := by
    norm_num [stripResponse]
  linarith only [mul_le_mul_of_nonneg_right response scalePos.le, contact, parallel]

theorem heightOn_of_buffer_estimates (comparison : Spec.compact_signed_strip_quadratic_comparison)
    {param : ℝ} (positive : 0 < param) (atMostOne : param ≤ 1)
    {sectionMap height graph} (model : Presents param sectionMap height graph)
    (heightGate : ∀ logq label, label ∈ SharpContinuation.labels → |height logq label| ≤ 1 / 2 ^ 23)
    (tangent : ∀ point ∈ bufferCarrier param graph, graph.positivePairing point ∧ graph.slope point ≤ 1 / 16)
    (tensor : ∀ point ∈ bufferCarrier param graph, length (grad graph.distance point) ≤ 1301 / 1000 ∧
      hessianBound graph.distance point (1201 / 100))
    (parallel : ∀ point ∈ bufferCarrier param graph, |parallelTrace (radialDrift param) graph.distance point| ≤
      1 / 2 ^ 30 + 97 * |graph.distance point|)
    (prescribed : ∀ point ∈ bufferCarrier param graph,
      |weightedMean (radialDrift param) graph.defining point| ≤ 1 / 2 ^ 30)
    {boundary : ℝ} (boundaryNonneg : 0 ≤ boundary) (slices : BracketingHeightSlices param height boundary) :
    HeightOn height (Icc (3 / 8) 11) ((33 / 32) * boundary + (1 / 2 ^ 30) / 1024) := by
  intro logq label core valid
  obtain ⟨left, right, leftTime, rightTime, sliceBound⟩ := slices logq core
  have coreTime : timeAt param logq ∈ timeStrip param (3 / 8) 11 := by
    change radialVariable param (timeAt param logq) ∈ Icc (3 / 8 : ℝ) 11
    rwa [radius_timeAt positive]
  have window := coreTime_buffer ⟨positive.le, atMostOne⟩ coreTime (width := 1 / 128) le_rfl
  have between : Icc (timeAt param left) (timeAt param right) ⊆
      Icc (timeAt param logq - 1 / 128) (timeAt param logq + 1 / 128) :=
    Icc_subset_Icc leftTime.1 rightTime.2
  have injective : Function.Injective (timeAt param) := by
    intro first second same
    apply Real.exp_injective
    simpa only [radius_timeAt positive] using congrArg (radialVariable param) same
  have ends (point : Point 6) (member : point ∈ graph.carrier)
      (edge : point.1 = timeAt param left ∨ point.1 = timeAt param right) : |graph.distance point| ≤ boundary := by
    have inSlab : point.1 ∈ Icc (timeAt param left) (timeAt param right) := by
      have order : timeAt param left ≤ timeAt param right := leftTime.2.trans rightTime.1
      rcases edge with same | same <;> rw [same]
      · exact ⟨le_rfl, order⟩
      · exact ⟨order, le_rfl⟩
    obtain ⟨other, radial, angle, closedLabel, rotation, rfl⟩ := model.covers point ⟨member, window (between inSlab)⟩
    rw [(model.atHeight radial closedLabel (heightGate other angle closedLabel) rotation).2]
    change timeAt param other = timeAt param left ∨ timeAt param other = timeAt param right at edge
    rcases edge with atLeft | atRight
    · rw [injective atLeft]; exact (sliceBound angle closedLabel).1
    · rw [injective atRight]; exact (sliceBound angle closedLabel).2
  have contacts (point : Point 6) (member : point ∈ graph.carrier)
      (inSlab : point.1 ∈ Icc (timeAt param left) (timeAt param right)) := by
    have timeBounds := between inSlab
    have buffered : point ∈ bufferCarrier param graph := ⟨member, window timeBounds⟩
    have close : |point.1 - timeAt param logq| ≤ 1 / 128 := abs_le.mpr
      ⟨by linarith only [timeBounds.1], by linarith only [timeBounds.2]⟩
    exact fun (sign scale : ℝ) (signed : |sign| = 1) (scalePos : 0 < scale) =>
      contact_on_buffer positive.le buffered (tangent point buffered).1 (tangent point buffered).2
        (tensor point buffered).1 (tensor point buffered).2 (parallel point buffered) (prescribed point buffered)
        (center := timeAt param logq) (sign := sign) (scale := scale) close signed scalePos
  have radial : Real.exp logq ∈ Icc (1 / 3) 12 :=
    ⟨le_trans (by norm_num) core.1, le_trans core.2 (by norm_num)⟩
  obtain ⟨member, distance⟩ := model.atHeight radial valid (heightGate logq label valid) 1
  have estimate := comparison 6 graph (timeStrip param (1 / 3) 12) (timeAt param logq) (1 / 128)
    (timeAt param left) (timeAt param right) boundary (3 / 10) (3 * (1 / 2 ^ 30)) 97
    (by norm_num) boundaryNonneg (by norm_num) (by norm_num) (by norm_num) model.closed window
    leftTime rightTime ends contacts _ member ⟨leftTime.2, rightTime.1⟩
  rw [distance] at estimate
  refine estimate.trans ((div_le_iff₀ (by norm_num)).mpr ?_)
  linarith only [boundaryNonneg]

end Cartan.FoldedCoreSlab
