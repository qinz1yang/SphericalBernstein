import Cartan.Lib.FoldedContactShiftEnergy

noncomputable section

open Filter Topology Set

namespace Cartan.FoldedContactHessianContinuity

open FoldedChamberHessianFiber

abbrev Input := ((Fin 4 → ℝ) × ℝ × ℝ) × (ℝ × Vec 2) × (ℝ × Vec 2)

def sample (input : Input) : Fiber := ⟨input.1.1, input.1.2.1, input.1.2.2⟩

def densityLine (arg : Input × ℝ) : ℝ :=
  (sample arg.1).density (arg.1.2.1.1 + arg.2 * arg.1.2.2.1) (arg.1.2.1.2 + arg.2 • arg.1.2.2.2)

private theorem line_smooth (input : Input)
    (nonzero : Real.cos input.2.1.1 - input.1.1 0 * Real.sin input.2.1.1 ≠ 0) :
    ContDiffAt ℝ 2 densityLine (input,0) := by
  let angle := fun arg : Input × ℝ => arg.1.2.1.1 + arg.2 * arg.1.2.2.1
  let cov := fun arg : Input × ℝ => arg.1.2.1.2 + arg.2 • arg.1.2.2.2
  let stretch := fun (arg : Input × ℝ) (index : Fin 4) => Real.cos (angle arg) - arg.1.1.1 index * Real.sin (angle arg)
  let ratio := fun arg : Input × ℝ => Real.sqrt (1 + arg.1.1.2.1 ^ 2)
  have positive : 0 < 1 + input.1.2.1 ^ 2 := by positivity
  have ratioPos : 0 < ratio (input,0) := Real.sqrt_pos.mpr positive
  have denom : stretch (input,0) 0 ≠ 0 := by simpa [stretch, angle] using nonzero
  have hAngle : ContDiff ℝ 2 angle := by dsimp [angle]; fun_prop
  have hCov : ContDiff ℝ 2 cov := by dsimp [cov]; fun_prop
  have hStretch (index : Fin 4) : ContDiff ℝ 2 (fun arg => stretch arg index) := by dsimp [stretch]; fun_prop
  have hRatio : ContDiffAt ℝ 2 ratio (input,0) := by dsimp [ratio]; fun_prop (disch := positivity)
  have hMeridian : ContDiffAt ℝ 2 (fun arg => cov arg 0 / stretch arg 0) (input,0) := by
    apply ContDiffAt.div _ (hStretch 0).contDiffAt denom
    exact ((contDiff_piLp 2).mp hCov 0).contDiffAt
  have hNorm : ContDiffAt ℝ 2 (fun arg => arg.1.1.2.1 + ratio arg * cov arg 1 +
      Real.sin (angle arg) * arg.1.1.2.2 * (cov arg 0 / stretch arg 0)) (input,0) := by
    apply ContDiffAt.add
    · exact (by fun_prop : ContDiffAt ℝ 2 (fun arg : Input × ℝ => arg.1.1.2.1) _).add
        (hRatio.mul ((contDiff_piLp 2).mp hCov 1).contDiffAt)
    · exact (hAngle.contDiffAt.sin.mul (by fun_prop)).mul hMeridian
  change ContDiffAt ℝ 2 (fun arg => (∏ index, stretch arg index) * Real.sqrt
    (1 + (cov arg 0 / stretch arg 0) ^ 2 + (arg.1.1.2.1 + ratio arg * cov arg 1 +
      Real.sin (angle arg) * arg.1.1.2.2 * (cov arg 0 / stretch arg 0)) ^ 2) / ratio arg) (input,0)
  apply ContDiffAt.div _ hRatio ratioPos.ne'
  apply ContDiffAt.mul
  · fun_prop
  · apply ContDiffAt.sqrt _ (by positivity)
    exact (contDiffAt_const.add (hMeridian.pow 2)).add (hNorm.pow 2)

private theorem last_partial {order : ℕ} {arg : Input × ℝ} {field : Input × ℝ → ℝ}
    (smooth : ContDiffAt ℝ (order + 1) field arg) :
    ContDiffAt ℝ order (fun pos => deriv (fun amp => field (pos.1,amp)) pos.2) arg := by
  apply (smooth.fderiv_right_succ.clm_apply (contDiffAt_const (c := ((0,1) : Input × ℝ)))).congr_of_eventuallyEq
  filter_upwards [smooth.eventually (by simp)] with pos hs
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt pos.2
    ((hasDerivAt_const pos.2 pos.1).prodMk (hasDerivAt_id' pos.2))).deriv

theorem hessian_continuousAt (input : Input)
    (nonzero : Real.cos input.2.1.1 - input.1.1 0 * Real.sin input.2.1.1 ≠ 0) :
    ContinuousAt (fun arg : Input => (sample arg).hessian arg.2.1.1 arg.2.1.2 arg.2.2.1 arg.2.2.2) input := by
  have first := last_partial (order := 1) (line_smooth input nonzero)
  have second := (last_partial (order := 0) first).continuousAt
  exact second.comp (f := fun arg : Input => (arg,0)) (by fun_prop)

end Cartan.FoldedContactHessianContinuity
