import Cartan.Lib.MovingAngularTubeJets

noncomputable section

open scoped ContDiff

namespace Cartan.AngularCylinder.CenterDifferential

theorem graphVelocity {dim : ℕ} (tube : AngularTube dim) {base : Point dim}
    (inside : base ∈ tube.patch) {height : Point dim → ℝ}
    (heightDiff : DifferentiableAt ℝ height base) (dir : Point dim) :
    fderiv ℝ (fun label => tube.ray label (height label)) base dir =
      (dir.1, Real.cos (height base) • fderiv ℝ tube.center base dir +
        Real.sin (height base) • fderiv ℝ tube.normal base dir +
        fderiv ℝ height base dir • ((-Real.sin (height base)) • tube.center base +
          Real.cos (height base) • tube.normal base)) := by
  have near := tube.patch_open.mem_nhds inside
  have centerDiff := (tube.smooth_center.contDiffAt near).differentiableAt (by simp)
  have normalDiff := (tube.smooth_normal.contDiffAt near).differentiableAt (by simp)
  have azimuth := (heightDiff.hasFDerivAt.cos.smul centerDiff.hasFDerivAt).add
    (heightDiff.hasFDerivAt.sin.smul normalDiff.hasFDerivAt)
  change fderiv ℝ (fun pos : Point dim => (pos.1,
    (((fun label => Real.cos (height label)) • tube.center +
      (fun label => Real.sin (height label)) • tube.normal) pos))) base dir = _
  rw [(hasFDerivAt_fst.prodMk azimuth).fderiv]
  apply Prod.ext
  · rfl
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] <;> module

theorem centerVelocity {dim : ℕ} (tube : AngularTube dim) {base : Point dim}
    (inside : base ∈ tube.patch) (dir : Point dim) :
    fderiv ℝ (fun label => tube.ray label 0) base dir = (dir.1, fderiv ℝ tube.center base dir) := by
  simpa using graphVelocity tube inside (height := fun _ => 0) (differentiableAt_const _) dir

private theorem lengthFormula {size : ℕ} (time : ℝ) (motion : Vector size) :
    length (time, motion) = Real.sqrt (time ^ 2 + ‖motion‖ ^ 2) := by
  simp only [length, pairing, real_inner_self_eq_norm_sq, pow_two]

private theorem componentBounds {size : ℕ} (time : ℝ) (motion : Vector size) :
    |time| ≤ length (time, motion) ∧ ‖motion‖ ≤ length (time, motion) := by
  rw [lengthFormula]
  constructor <;> apply Real.le_sqrt_of_sq_le
  · rw [sq_abs]; linarith [sq_nonneg ‖motion‖]
  · linarith [sq_nonneg time]

private theorem lengthPerturbation {size : ℕ} (time : ℝ) (motion initial extra : Vector size)
    (contract : ‖initial‖ ≤ ‖motion‖) :
    length (time, initial + extra) ≤ length (time, motion) + ‖extra‖ := by
  have hnorm := (norm_add_le initial extra).trans (add_le_add_left contract ‖extra‖)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hnorm
  have baseBound := (componentBounds time motion).2
  rw [lengthFormula] at baseBound
  rw [lengthFormula, lengthFormula, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith only [hsq, Real.sq_sqrt (show 0 ≤ time ^ 2 + ‖motion‖ ^ 2 by positivity),
    mul_le_mul_of_nonneg_right baseBound (norm_nonneg extra)]

theorem graphLength {size : ℕ} (center normal motion normalMotion : Vector size)
    (time angle heightVel curvature heightBound : ℝ)
    (unitCenter : ‖center‖ = 1) (unitNormal : ‖normal‖ = 1)
    (orthog : inner ℝ center normal = 0) (centerPerp : inner ℝ motion center = 0)
    (curvatureNonneg : 0 ≤ curvature) (angleBound : |angle| ≤ heightBound)
    (residualBound : ‖normalMotion + inner ℝ motion normal • center‖ ≤
      curvature * (‖motion‖ + |time|)) :
    length (time, Real.cos angle • motion + Real.sin angle • normalMotion +
      heightVel • ((-Real.sin angle) • center + Real.cos angle • normal)) ≤
      (1 + 2 * curvature * heightBound) * length (time, motion) + |heightVel| := by
  let speed := inner ℝ motion normal
  let residual := normalMotion + speed • center
  let radial := (-Real.sin angle) • center + Real.cos angle • normal
  let initial := Real.cos angle • motion + (-Real.sin angle * speed) • center
  have speedBound : |speed| ≤ ‖motion‖ := by
    simpa [speed, unitNormal] using abs_real_inner_le_norm motion normal
  have contract : ‖initial‖ ≤ ‖motion‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    dsimp only [initial]
    rw [norm_add_sq_real]
    simp only [real_inner_smul_left, real_inner_smul_right, centerPerp, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, unitCenter, one_pow, mul_one, even_two.neg_pow]
    have speedSq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 speedBound
    rw [sq_abs] at speedSq
    nlinarith only [mul_le_mul_of_nonneg_left speedSq (sq_nonneg (Real.sin angle)),
      congrArg (fun value : ℝ => value * ‖motion‖ ^ 2) (Real.sin_sq_add_cos_sq angle)]
  have radialUnit : ‖radial‖ = 1 := by
    suffices hsq : ‖radial‖ ^ 2 = 1 by nlinarith [norm_nonneg radial]
    dsimp only [radial]
    rw [norm_add_sq_real]
    simpa [real_inner_smul_left, real_inner_smul_right, orthog, norm_smul, unitCenter, unitNormal,
      Real.norm_eq_abs] using Real.sin_sq_add_cos_sq angle
  have split : Real.cos angle • motion + Real.sin angle • normalMotion + heightVel • radial =
      initial + (Real.sin angle • residual + heightVel • radial) := by
    dsimp only [initial, residual]; module
  have parts := componentBounds time motion
  have residualLe : ‖residual‖ ≤ curvature * (2 * length (time, motion)) :=
    residualBound.trans (mul_le_mul_of_nonneg_left (by linarith [parts.1, parts.2]) curvatureNonneg)
  have scaled := mul_le_mul (Real.abs_sin_le_abs.trans angleBound) residualLe
    (norm_nonneg residual) ((abs_nonneg angle).trans angleBound)
  change length (time, Real.cos angle • motion + Real.sin angle • normalMotion + heightVel • radial) ≤ _
  rw [split]
  have triangle := lengthPerturbation time motion initial (Real.sin angle • residual + heightVel • radial) contract
  have extra := norm_add_le (Real.sin angle • residual) (heightVel • radial)
  simp only [norm_smul, Real.norm_eq_abs, radialUnit, mul_one] at extra
  linarith

end Cartan.AngularCylinder.CenterDifferential
