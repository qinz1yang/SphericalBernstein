import Cartan.Lib.FoldedCoreSlabAdjacentSlices
import Cartan.Proof.angular_level_local_maximum_test
import Cartan.Proof.angular_quadratic_contact_trace_bound
import Cartan.Proof.compact_signed_strip_quadratic_comparison

noncomputable section

open Set

namespace Cartan.FoldedCoreSlabMidpointComparison

open AngularCylinder FoldedCoreSlab FoldedCoreSlabAdjacentSlices FoldedSharpStripEstimates SharpContinuation

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

def ContactEstimate (param : ℝ) (graph : LevelGraph 6) : Prop :=
  ∀ point ∈ bufferCarrier param graph, ∀ center sign scale : ℝ,
    |point.1 - center| ≤ 1 / 256 → |sign| = 1 → 0 < scale →
    IsLocalMaxOn (stripQuadraticTest graph.distance center sign scale) graph.carrier point →
      (3 / 50) * scale ≤ 3 * (1 / 2 ^ 30) + 97 * |graph.distance point|

theorem height_of_contacts (positive : 0 < param) (upper : param ≤ 1)
    (model : Presents param sectionMap height graph)
    (continuous : ContinuousOn (Function.uncurry height) (univ ×ˢ labels))
    (gate : ∀ logq label, label ∈ labels → |height logq label| ≤ 1 / 2 ^ 23)
    (contacts : ContactEstimate param graph) {boundary : ℝ} (nonnegative : 0 ≤ boundary)
    (slices : BracketingHeightSlices param height boundary) :
    HeightOn height (Icc (3 / 8) 11) ((33 / 32) * boundary + (1 / 2 ^ 30) / 1024) := by
  intro logq label core valid
  let clock := timeAt param logq
  have coreTime : clock ∈ timeStrip param (3 / 8) 11 := by
    change radialVariable param (timeAt param logq) ∈ Icc (3 / 8 : ℝ) 11
    rwa [radius_time positive]
  obtain ⟨left, leftAt, right, rightAt, width, good⟩ := tight_slices positive upper continuous slices coreTime
  let mid := (left + right) / 2
  have leftIn : left ∈ Icc (mid - 1 / 256) mid := by
    dsimp only [mid]; constructor <;> linarith [leftAt.2, rightAt.1]
  have rightIn : right ∈ Icc mid (mid + 1 / 256) := by
    dsimp only [mid]; constructor <;> linarith [leftAt.2, rightAt.1]
  have window : Icc (mid - 1 / 256) (mid + 1 / 256) ⊆ timeStrip param (1 / 3) 12 := by
    apply Subset.trans _ (coreTime_buffer ⟨positive.le, upper⟩ coreTime (width := 1 / 128) le_rfl)
    exact Icc_subset_Icc (by linarith [leftAt.2, rightAt.1, rightIn.2])
      (by linarith [leftAt.2, rightAt.1, leftIn.1])
  have between := Icc_subset_Icc leftIn.1 rightIn.2
  have ends (point : Point 6) (member : point ∈ graph.carrier) (edge : point.1 = left ∨ point.1 = right) :
      |graph.distance point| ≤ boundary := by
    have span : point.1 ∈ Icc left right := by
      have order := leftAt.2.trans rightAt.1
      rcases edge with eqn | eqn <;> rw [eqn]
      · exact ⟨le_rfl, order⟩
      · exact ⟨order, le_rfl⟩
    obtain ⟨other, radial, angle, closedAngle, rotation, rfl⟩ := model.covers point ⟨member, window (between span)⟩
    rw [(model.atHeight radial closedAngle (gate other angle closedAngle) rotation).2]
    change timeAt param other = left ∨ timeAt param other = right at edge
    have inverse : logRadius param (timeAt param other) = other := by
      rw [logRadius, radius_time positive, max_eq_right radial.1, Real.log_exp]
    rw [← inverse]
    rcases edge with atLeft | atRight
    · rw [atLeft]; exact (good angle closedAngle).1
    · rw [atRight]; exact (good angle closedAngle).2
  have localBound (point : Point 6) (member : point ∈ graph.carrier) (span : point.1 ∈ Icc left right)
      (sign scale : ℝ) (signed : |sign| = 1) (scalePos : 0 < scale) :=
    contacts point ⟨member, window (between span)⟩ mid sign scale (abs_le.mpr
      ⟨by linarith [(between span).1], by linarith [(between span).2]⟩) signed scalePos
  have radial : Real.exp logq ∈ Icc (1 / 3 : ℝ) 12 :=
    ⟨le_trans (by norm_num) core.1, le_trans core.2 (by norm_num)⟩
  obtain ⟨member, distance⟩ := model.atHeight radial valid (gate logq label valid) 1
  have result := Proof.compact_signed_strip_quadratic_comparison 6 graph (timeStrip param (1 / 3) 12)
    mid (1 / 256) left right boundary (3 / 50) (3 * (1 / 2 ^ 30)) 97 (by norm_num) nonnegative
    (by norm_num) (by norm_num) (by norm_num) model.closed window leftIn rightIn ends localBound _ member
    ⟨leftAt.2, rightAt.1⟩
  rw [distance] at result
  exact result.trans ((div_le_iff₀ (by norm_num)).mpr (by linarith only [nonnegative]))

theorem contacts_of_tensor (nonnegative : 0 ≤ param)
    (tangent : ∀ point ∈ bufferCarrier param graph, graph.positivePairing point ∧ graph.slope point ≤ 1 / 16)
    (tensor : ∀ point ∈ bufferCarrier param graph, length (grad graph.distance point) ≤ 1301 / 1000 ∧
      hessianBound graph.distance point 51)
    (parallel : ∀ point ∈ bufferCarrier param graph, |parallelTrace (radialDrift param) graph.distance point| ≤
      1 / 2 ^ 30 + 97 * |graph.distance point|)
    (prescribed : ∀ point ∈ bufferCarrier param graph, |weightedMean (radialDrift param) graph.defining point| ≤ 1 / 2 ^ 30) :
    ContactEstimate param graph := by
  intro point member center sign scale near signed positive maximum
  have smooth : ContDiffAt ℝ 2 graph.distance point :=
    (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member.1.1)).of_le (by decide)
  have testSmooth : ContDiffAt ℝ 2 (stripQuadraticTest graph.distance center sign scale) point :=
    (contDiffAt_const.mul smooth).add (contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).pow 2))
  obtain ⟨critical, nonpos⟩ := Proof.angular_level_local_maximum_test 6 (by decide) graph _
    (radialDrift param) point member.1 (tangent point member).1 testSmooth maximum
  have bound := Proof.angular_quadratic_contact_trace_bound 6 (by decide) graph point (radialDrift param)
    (1301 / 1000) 51 (1 / 2 ^ 30) center (1 / 256) sign scale member.1 (tangent point member).1
    (tangent point member).2 (tensor point member).1 (tensor point member).2 (prescribed point member)
    (radialDrift_buffer_le nonnegative member.2) (by norm_num) (by norm_num) (by constructor <;> norm_num)
    near signed positive critical nonpos
  have response : (3 / 50 : ℝ) ≤ stripResponse (1301 / 1000) 51 (1 / 256) := by norm_num [stripResponse]
  linarith only [mul_le_mul_of_nonneg_right response positive.le, bound, parallel point member]

end Cartan.FoldedCoreSlabMidpointComparison
