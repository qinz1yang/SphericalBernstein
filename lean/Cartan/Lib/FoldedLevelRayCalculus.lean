import Cartan.Lib.FoldedLevelAngleClosure
import Cartan.Lib.FoldedContactRegularFrame

noncomputable section

namespace Cartan.FoldedLevelRayCalculus

open Set Filter Topology Real AngularCylinder FoldedLevelAngleClosure FoldedContactGram
open scoped InnerProductSpace

abbrev potential (graph : LevelGraph 6) (point : Point 6) := graph.distance point - graph.defining point

theorem test_curve {graph : LevelGraph 6} {path : ℝ → Point 6} {site : ℝ} {vel : Point 6}
    (rate : HasDerivAt path vel site) (inside : path site ∈ graph.tube)
    (unit : ∀ᶠ arg in 𝓝 site, ‖(path arg).2‖ = 1) :
    HasDerivAt (fun arg => potential graph (path arg)) (pairing (discrepancy graph (path site)) vel) site := by
  have near := graph.tube_open.mem_nhds inside
  have first := (graph.smooth_distance.contDiffAt near).differentiableAt (by simp)
  have second := (graph.smooth_defining.contDiffAt near).differentiableAt (by simp)
  have eqn : (fun arg => ⟪(path arg).2, (path arg).2⟫_ℝ) =ᶠ[𝓝 site] fun _ => (1:ℝ) := by
    filter_upwards [unit] with arg h using by simp [h]
  have sndRate : HasDerivAt (fun arg => (path arg).2) vel.2 site :=
    (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt site rate
  have orth := (sndRate.inner ℝ sndRate).deriv.symm.trans (eqn.deriv_eq.trans (deriv_const ..))
  rw [real_inner_comm vel.2] at orth
  have tang : IsCylTangent (path site) vel := by unfold IsCylTangent; rw [real_inner_comm]; linarith only [orth]
  rw [discrepancy, dot_sub_left, dot_grad first tang, dot_grad second tang]
  exact (first.hasFDerivAt.comp_hasDerivAt site rate).sub (second.hasFDerivAt.comp_hasDerivAt site rate)

def clock (param logq : ℝ) := stripTime param (Real.exp logq)

theorem clock_pos {param : ℝ} (hp : 0 < param) (logq : ℝ) : 0 < clock param logq := by
  simp only [clock, stripTime, ite_eq_right hp.ne', Real.arsinh_pos_iff]
  positivity

theorem clock_rate {param : ℝ} (hp : 0 < param) (logq : ℝ) :
    HasDerivAt (clock param) (timeRate param logq)⁻¹ logq := by
  have hd := (hasDerivAt_stripTime hp.le (Real.exp_pos logq)).comp logq (Real.hasDerivAt_exp logq)
  apply hd.congr_deriv
  unfold timeRate
  have expSq : Real.exp (2 * logq) = Real.exp logq ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
  have factor : 1 + param / Real.exp (2 * logq) = (Real.exp logq ^ 2 + param) / Real.exp logq ^ 2 := by
    rw [expSq]; field_simp
  rw [factor, Real.sqrt_div (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  simp [div_eq_mul_inv, mul_comm]

variable {points : Field (Vec 3)} {param logq label : ℝ}

theorem fixed_label_rate (fr : Frame points param logq label) (amplitude : ℝ) :
    let sl := measureSlice points param logq label
    HasDerivAt (fun angle => parallelSlice points logq angle amplitude)
      (((cos amplitude - sl.curv 0 * sin amplitude) * sl.length) • FoldedContactGram.tangent points logq label) label := by
  have part {field : Field (Vec 3)} (diff : DifferentiableAt ℝ (Function.uncurry field) (logq,label)) :
      HasDerivAt (field logq) (derivAxis 1 field logq label) label :=
    (diff.comp (f := fun arg : ℝ => (logq,arg)) label (by fun_prop)).hasDerivAt
  have hd := ((part fr.positionDiff).const_smul (cos amplitude)).add ((part fr.normalDiff).const_smul (sin amplitude))
  rw [fr.angularPoint, fr.angularNormal, smul_smul, smul_smul, ← add_smul] at hd
  apply hd.congr_deriv
  congr 1
  ring

theorem fixed_time_rate (fr : Frame points param logq label) (hp : 0 < param) (amplitude : ℝ) :
    let sl := measureSlice points param logq label
    let stretch := cos amplitude - sl.curv 0 * sin amplitude
    let shift := stretch * sl.drift * sl.length - sin amplitude * (speedRate points param logq label / sl.length)
    HasDerivAt (fun time => parallelSlice points time label amplitude) ((timeRate param logq)⁻¹ •
      (sl.speed • ray points logq label amplitude + shift • FoldedContactGram.tangent points logq label)) logq := by
  let rate := timeRate param logq
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have part {field : Field (Vec 3)} (diff : DifferentiableAt ℝ (Function.uncurry field) (logq,label)) :
      HasDerivAt (fun time => field time label) (derivAxis 0 field logq label) logq :=
    (diff.comp (f := fun arg : ℝ => (arg,label)) logq (by fun_prop)).hasDerivAt
  have hd := ((part fr.positionDiff).const_smul (cos amplitude)).add ((part fr.normalDiff).const_smul (sin amplitude))
  apply hd.congr_deriv
  apply smul_right_injective (M := Vec 3) ratePos.ne'
  change rate • _ = rate • (rate⁻¹ • _)
  rw [smul_inv_smul₀ ratePos.ne', smul_add, smul_comm rate (cos amplitude), smul_comm rate (sin amplitude)]
  rw [show rate • derivAxis 0 points logq label = _ from fr.timePoint,
    show rate • derivAxis 0 (sliceNormal points) logq label = _ from fr.timeNormal]
  ext idx
  simp [ray, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem amplitude_rate (points : Field (Vec 3)) (logq label amplitude : ℝ) :
    HasDerivAt (parallelSlice points logq label) (ray points logq label amplitude) amplitude :=
  ((Real.hasDerivAt_cos amplitude).smul_const _).add ((Real.hasDerivAt_sin amplitude).smul_const _)

end Cartan.FoldedLevelRayCalculus
