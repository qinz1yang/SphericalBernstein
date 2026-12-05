import Cartan.Lib.FoldedBarrierRawEuler
import Cartan.Lib.FoldedHessianMeridianCharts
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Lib.FoldedMeridianFrenet
import Cartan.Lib.CylinderTailWeight

noncomputable section

namespace Cartan.FoldedBarrierFittedRegularity

open Set Filter Function Topology Folded FoldedSquareTube FoldedBarrierRawEuler FoldedContactGram
open FoldedHessianMeridianCharts FoldedContactDensitySmoothEval
open scoped InnerProductSpace

theorem positive_wall : 0 < wall := div_pos Real.pi_pos (by norm_num)

theorem chamber_mem {label : ℝ} (hl : label ∈ Icc (0 : ℝ) wall) : label ∈ labels :=
  ⟨(neg_nonpos.mpr positive_wall.le).trans hl.1,hl.2⟩

theorem label_limit {label : ℝ} (hl : label ∈ Icc (0 : ℝ) wall) : (𝓝[Ioo 0 wall] label).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rwa [closure_Ioo positive_wall.ne]

theorem label_cos {label : ℝ} (hl : label ∈ Ioo (0 : ℝ) wall) : 0 < Real.cos (3 * label) := by
  apply Real.cos_pos_of_mem_Ioo
  obtain ⟨lo, hi⟩ := hl
  change label < Real.pi / 6 at hi
  constructor <;> linarith [Real.pi_pos]

theorem weight_pos {param : ℝ} (hp : 0 < param) (time : ℝ) : 0 < timeWeight param time / timeRate param time :=
  div_pos (CylinderTailWeight.weight_pos hp.le _) (by unfold timeRate; positivity)

theorem mass_lower {data : MovingData} {param time label : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (hl : label ∈ Ioo (0 : ℝ) wall) : (timeWeight param time / timeRate param time / 4096) * Real.cos (3 * label) ≤
      mass (angularSlice data param) param (time,label) := by
  have hj := (tube.regular time label 0 hl (by norm_num)).2.1
  change 1 / 4096 ≤ _ / Real.cos (3 * label) at hj
  have small := (le_div_iff₀ (label_cos hl)).mp hj
  have := mul_le_mul_of_nonneg_left small (weight_pos hp time).le
  dsimp only [mass, Prod.fst, Prod.snd]
  linarith only [this]

private theorem frameAt {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (chart : FittedChart data param) (time : ℝ) {label : ℝ} (hl : label ∈ labels) : Frame (angularSlice data param) param time label :=
  FoldedContactRegularFrame.of_regular param (FoldedFittedCenterHessian.fitted_smooth tube (time,label))
    (Eventually.of_forall (fitted_unit data tube)) (norm_pos_iff.mp (fitted_length (site := (time,label)) chart hl))

theorem cross_ne {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (chart : FittedChart data param)
    (time : ℝ) {label : ℝ} (hl : label ∈ labels) : let pts := angularSlice data param
    crossVec (pts time label) (derivAxis 1 pts time label) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  have frame := frameAt tube chart time hl
  rw [FoldedContactFrameCalculus.cross_norm frame.pointUnit]
  · exact frame.positive.ne'
  · rw [frame.angularPoint, real_inner_smul_right, frame.pointTangent, mul_zero]

theorem curvature_bound {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (chart : FittedChart data param) (cylinder : CylinderBounds data param) (time : ℝ) {label : ℝ} (hl : label ∈ Icc (0 : ℝ) wall) :
    |(measureSlice (angularSlice data param) param time label).curv 0| ≤ 5 := by
  let pts := angularSlice data param
  let site := (time,label)
  let field := fun p : ℝ × FoldedHessianMeridianJet.Site => pts p.2.1 p.2.2
  have smooth : ContDiffAt ℝ 2 field (0,site) := (FoldedFittedCenterHessian.fitted_smooth tube site).comp
    (f := Prod.snd) (0,site) contDiffAt_snd
  have cont := FoldedHessianMeridianJet.entries_joint (field := field) hp.le smooth
    (cross_ne tube chart time (chamber_mem hl)) (fitted_length (site := site) chart (chamber_mem hl)).ne'
  have inc : ContinuousAt (fun z : ℝ => ((0 : ℝ),(time,z))) label := by fun_prop
  have curv : ContinuousAt (fun z => |(measureSlice pts param time z).curv 0|) label :=
    ((continuousAt_pi.mp cont 3).comp (f := fun z : ℝ => ((0 : ℝ),(time,z))) inc).abs
  let _ := label_limit hl
  apply le_of_tendsto (x := 𝓝[Ioo 0 wall] label) (curv.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have bound := (cylinder.slice time z hz).1
  let k := (measureSlice pts param time z).curv
  have term : k 0 ^ 2 ≤ ∑ idx, k idx ^ 2 := Finset.single_le_sum (f := fun idx => k idx ^ 2)
    (fun idx _ => sq_nonneg _) (Finset.mem_univ 0)
  change (∑ idx, k idx ^ 2) < 25 at bound
  change |k 0| ≤ 5
  nlinarith only [term, bound, sq_abs (k 0), abs_nonneg (k 0)]

theorem trial_small {amp : ℝ} (ha : |amp| ≤ 1 / 2 ^ 20) (time label : ℝ) : |trial amp time label| ≤ 1 / 100 := by
  have sine : |Real.sin (3 * label)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have size : |FoldedBindingBarrierComparison.shape label| ≤ 7 := by
    unfold FoldedBindingBarrierComparison.shape
    calc
      _ ≤ |1 + 5 * Real.sin (3 * label)| + |Real.sin (3 * label) ^ 2| := abs_sub ..
      _ ≤ (|1| + |5| * |Real.sin (3 * label)|) + |Real.sin (3 * label)| ^ 2 := by
        rw [← abs_mul, ← abs_pow]; gcongr; exact abs_add_le ..
      _ ≤ 7 := by
        have hs : |Real.sin (3 * label)| ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr sine
        rw [abs_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
        linarith only [sine, hs]
  change |amp * _| ≤ _
  rw [abs_mul]
  exact (mul_le_mul ha size (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem column_ne {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    (chart : FittedChart data param) (cylinder : CylinderBounds data param) (time : ℝ) {label angle : ℝ}
    (hl : label ∈ Icc (0 : ℝ) wall) (ha : |angle| ≤ 1 / 100) (slope : ℝ) :
    angularColumn (angularSlice data param) (time,label) angle slope ≠ 0 := by
  let pts := angularSlice data param
  let sl := measureSlice pts param time label
  let along := tangent pts time label
  have fr := frameAt tube chart time (chamber_mem hl)
  have pos : 0 < Real.cos angle - sl.curv 0 * Real.sin angle := by
    have cosClose : |Real.cos angle - 1| ≤ |angle| := by simpa only [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le angle 0
    have term := (le_abs_self (sl.curv 0 * Real.sin angle)).trans <| (abs_mul _ _).le.trans
      (mul_le_mul (curvature_bound hp tube chart cylinder time hl) (Real.abs_sin_le_abs.trans ha) (abs_nonneg _) (by norm_num))
    linarith only [(abs_le.mp cosClose).1, ha, term]
  have line (func : Field (Vec 3)) (hs : DifferentiableAt ℝ (uncurry func) (time,label)) : DifferentiableAt ℝ (func time) label :=
    hs.comp (f := fun z : ℝ => (time,z)) label (by fun_prop)
  have surface : deriv (fun z => parallelSlice pts time z angle) label = Real.cos angle • derivAxis 1 pts time label +
      Real.sin angle • derivAxis 1 (sliceNormal pts) time label :=
    ((((line _ fr.positionDiff).hasDerivAt).const_smul (Real.cos angle)).add
      (((line _ fr.normalDiff).hasDerivAt).const_smul (Real.sin angle))).deriv
  have vert : deriv (parallelSlice pts time label) angle = (-Real.sin angle) • pts time label + Real.cos angle • sliceNormal pts time label :=
    (((Real.hasDerivAt_cos angle).smul_const _).add ((Real.hasDerivAt_sin angle).smul_const _)).deriv
  intro hz
  have inner := congrArg (fun v : Vec 3 => ⟪v,along⟫_ℝ) hz
  change ⟪angularColumn pts (time,label) angle slope, along⟫_ℝ = ⟪0,along⟫_ℝ at inner
  simp only [angularColumn, surface, vert, fr.angularPoint, fr.angularNormal, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, along, pts, fr.tangentUnit, fr.normalTangent, fr.pointTangent, inner_zero_left] at inner
  have width := mul_pos fr.positive pos
  dsimp only [sl, pts] at width
  nlinarith only [inner, width]

end Cartan.FoldedBarrierFittedRegularity
