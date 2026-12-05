import Cartan.Lib.FoldedLevelRayCalculus
import Cartan.Lib.FoldedLevelAngleBudget

noncomputable section

namespace Cartan.FoldedLevelMeridianAngle

set_option backward.isDefEq.respectTransparency false

open Real Set Filter Topology AngularCylinder FoldedLevelAngleClosure FoldedLevelRayCalculus
open FoldedContactGram FoldedChamberHessianFiber SharpContinuation Folded
open scoped InnerProductSpace

def chart (points : Field (Vec 3)) (embed : Vec 3 →ₗᵢ[ℝ] Vec 6) (param timeSign logq label amplitude : ℝ) : Point 6 :=
  (timeSign * clock param logq, embed (parallelSlice points logq label amplitude))

def Reads (points : Field (Vec 3)) (embed : Vec 3 →ₗᵢ[ℝ] Vec 6) (param timeSign labelSign : ℝ)
    (height : Field ℝ) (graph : LevelGraph 6) : Prop :=
  ∀ logq label, label ∈ Ioo (0:ℝ) (π/6) → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 →
    let point := chart points embed param timeSign logq label amplitude
    point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ potential graph point = labelSign * height logq label

theorem meridian_norm {points : Field (Vec 3)} {param logq label : ℝ}
    (fr : Frame points param logq label) (amplitude : ℝ) (vec : Vec 3)
    (radial : ⟪parallelSlice points logq label amplitude,vec⟫_ℝ = 0)
    (normal : ⟪ray points logq label amplitude,vec⟫_ℝ = 0) :
    ‖vec‖ = |⟪vec,FoldedContactGram.tangent points logq label⟫_ℝ| := by
  simp only [parallelSlice, ray, inner_add_left, real_inner_smul_left] at radial normal
  have hx : ⟪points logq label,vec⟫_ℝ = 0 := by
    linear_combination cos amplitude * radial - sin amplitude * normal - ⟪points logq label,vec⟫_ℝ * Real.sin_sq_add_cos_sq amplitude
  have hn : ⟪sliceNormal points logq label,vec⟫_ℝ = 0 := by
    linear_combination sin amplitude * radial + cos amplitude * normal - ⟪sliceNormal points logq label,vec⟫_ℝ * Real.sin_sq_add_cos_sq amplitude
  have expand := FoldedContactFrameCalculus.frame_expand _ _ _ vec fr.pointUnit fr.normalUnit fr.tangentUnit fr.pointNormal fr.pointTangent fr.normalTangent
  simp only [hx,hn,zero_smul,zero_add] at expand
  exact (congrArg norm expand).trans (by rw [norm_smul, fr.tangentUnit, mul_one, Real.norm_eq_abs, real_inner_comm])

theorem read_angle {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param logq label amplitude timeSign labelSign : ℝ} {embed : Vec 3 →ₗᵢ[ℝ] Vec 6}
    (hp : 0 < param) (ht : |timeSign| = 1) (hs : |labelSign| = 1)
    (reads : Reads (sectionSlice sectionMap) embed param timeSign labelSign height graph)
    (hl : label ∈ Ioo (0:ℝ) (π/6)) (ha : |amplitude| ≤ 1 / 2 ^ 23)
    (fr : Frame (sectionSlice sectionMap) param logq label)
    (budget : (dataAt (sectionSlice sectionMap) param logq label).WithinBudget)
    (jet : ClosedJet param sectionMap height)
    (inPlane : ∃ vec : Vec 3, (discrepancy graph (chart (sectionSlice sectionMap) embed param timeSign logq label amplitude)).2 = embed vec) :
    length (discrepancy graph (chart (sectionSlice sectionMap) embed param timeSign logq label amplitude)) ≤ 1 / 4 := by
  let points := sectionSlice sectionMap
  let sample := chart points embed param timeSign
  let pos := sample logq label amplitude
  let delta := discrepancy graph pos
  let sl := measureSlice points param logq label
  let stretch := cos amplitude - sl.curv 0 * sin amplitude
  let shift := stretch * sl.drift * sl.length - sin amplitude * (speedRate points param logq label / sl.length)
  let along := FoldedContactGram.tangent points logq label
  let dir := ray points logq label amplitude
  let tangential := ⟪delta.2,embed along⟫_ℝ
  let rate := timeRate param logq
  have band : |amplitude| < 1 / 2 ^ 22 := ha.trans_lt (by norm_num)
  have valid := reads logq label hl amplitude band
  have angleNear : ∀ᶠ angle in 𝓝 amplitude, |angle| < (1:ℝ) / 2 ^ 22 := continuous_abs.continuousAt.eventually_lt continuousAt_const band
  have labelNear : ∀ᶠ angle in 𝓝 label, angle ∈ Ioo (0:ℝ) (π/6) := isOpen_Ioo.mem_nhds hl
  have ampPath : HasDerivAt (sample logq label) (0,embed dir) amplitude :=
    (hasDerivAt_const _ _).prodMk (embed.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (amplitude_rate points logq label amplitude))
  have ampTest := (test_curve ampPath valid.1 (angleNear.mono fun angle mem => (reads logq label hl angle mem).2.1)).deriv
  have ampEq : (fun angle => potential graph (sample logq label angle)) =ᶠ[𝓝 amplitude] fun _ => labelSign * height logq label :=
    angleNear.mono fun angle mem => (reads logq label hl angle mem).2.2
  have rayOrth : ⟪delta.2,embed dir⟫_ℝ = 0 := by
    simpa only [pairing,mul_zero,zero_add,deriv_const] using ampTest.symm.trans ampEq.deriv_eq
  have labelPath : HasDerivAt (fun angle => sample logq angle amplitude)
      (0, embed ((stretch * sl.length) • along)) label :=
    (hasDerivAt_const _ _).prodMk (embed.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (fixed_label_rate fr amplitude))
  have labelTest := (test_curve labelPath valid.1 (labelNear.mono fun angle mem => (reads logq angle mem amplitude band).2.1)).deriv
  have labelEq : (fun angle => potential graph (sample logq angle amplitude)) =ᶠ[𝓝 label] fun angle => labelSign * height logq angle :=
    labelNear.mono fun angle mem => (reads logq angle mem amplitude band).2.2
  have angular : stretch * sl.length * tangential = labelSign * derivAxis 1 height logq label := by
    simpa [pairing, tangential, delta, pos, derivAxis, deriv_const_mul_field, real_inner_smul_right] using labelTest.symm.trans labelEq.deriv_eq
  let timeVel : Point 6 := (timeSign * rate⁻¹, embed (rate⁻¹ • (sl.speed • dir + shift • along)))
  have timePath : HasDerivAt (fun time => sample time label amplitude) timeVel logq :=
    ((clock_rate hp logq).const_mul timeSign).prodMk
      (embed.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (fixed_time_rate fr hp amplitude))
  have timeTest := (test_curve timePath valid.1 (Eventually.of_forall fun time => (reads time label hl amplitude band).2.1)).deriv
  have timeEq : (fun time => potential graph (sample time label amplitude)) =ᶠ[𝓝 logq] fun time => labelSign * height time label :=
    Eventually.of_forall fun time => (reads time label hl amplitude band).2.2
  have readTime : pairing delta timeVel = labelSign * derivAxis 0 height logq label := timeTest.symm.trans (timeEq.deriv_eq.trans (deriv_const_mul_field _))
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have scaled : rate • timeVel = (timeSign,embed (sl.speed • dir + shift • along)) := by
    apply Prod.ext
    · change rate * (timeSign * rate⁻¹) = timeSign
      field_simp
    · change rate • embed (rate⁻¹ • _) = _
      rw [map_smul, smul_inv_smul₀ ratePos.ne']
  have radial : timeSign * delta.1 + shift * tangential = labelSign * (rate * derivAxis 0 height logq label) := by
    have scaledTest := congrArg (rate * ·) readTime
    rw [← dot_smul_right, scaled] at scaledTest
    simp only [pairing, map_add, map_smul, inner_add_right, real_inner_smul_right, rayOrth, mul_zero,zero_add] at scaledTest
    linear_combination scaledTest
  obtain ⟨alongBound,timeBound⟩ := FoldedLevelAngleBudget.components jet hl ha budget hs ht angular radial fr.positive
  obtain ⟨vec,hvec⟩ := inPlane
  change delta.2 = embed vec at hvec
  have cylOrth := (grad_mem valid.2.1 graph.distance).sub (grad_mem valid.2.1 graph.defining)
  change ⟪embed (parallelSlice points logq label amplitude),delta.2⟫_ℝ = 0 at cylOrth
  rw [hvec,LinearIsometry.inner_map_map] at cylOrth rayOrth
  have mag : ‖delta.2‖ = |tangential| := by
    simp only [tangential, hvec, LinearIsometry.norm_map, LinearIsometry.inner_map_map]
    exact meridian_norm fr amplitude vec cylOrth ((real_inner_comm ..).trans rayOrth)
  have angularSmall : ‖delta.2‖ ≤ 1/100 := mag.trans_le alongBound
  have timeSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)).2 timeBound
  have angleSq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)).2 angularSmall
  rw [sq_abs] at timeSq
  change length delta ≤ _
  apply (sq_le_sq₀ (length_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).mp
  rw [length_sq,dot_self]
  linarith only [timeSq,angleSq]

end Cartan.FoldedLevelMeridianAngle
