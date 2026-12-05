import Cartan.Lib.FittedPrescribedTubeMultiplier

noncomputable section

namespace Cartan.FoldedFittedCenterTubeMultiplier

open Set Function Folded

theorem center_conversion_differentiableAt {data : MovingData} {param : ℝ}
    (positive : 0 < param) (tube : BufferedTube data param) {coord : Coords 6}
    (chamber : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    DifferentiableAt ℝ (conversion data param false) coord := by
  let select := fun pos : Coords 6 => (pos 0, pos 1)
  let site := select coord
  let points := angularSlice data param
  let speed := fun pos : ℝ × ℝ => (measureSlice points param pos.1 pos.2).speed
  have selectDiff : DifferentiableAt ℝ select coord := by dsimp only [select]; fun_prop
  have rateDiff : DifferentiableAt ℝ (fun pos : ℝ × ℝ => timeRate param pos.1) site := by
    unfold timeRate
    fun_prop (disch := positivity)
  have partialDiff := (FoldedCofactorSpatialCalculus.derivAxis_contDiffAt (field := points)
    (order := 1) 0 (FoldedFittedCenterHessian.fitted_smooth tube site)).differentiableAt (by decide)
  have normalDiff := (FoldedFittedCenterHessian.fitted_frame tube (time := coord 0) chamber).normalDiff
  have speedDiff : DifferentiableAt ℝ speed site := (rateDiff.smul partialDiff).inner ℝ normalDiff
  have oneDiff : DifferentiableAt ℝ (fun _ : Coords 6 => (1 : ℝ)) coord := by fun_prop
  have factorDiff : DifferentiableAt ℝ (fun pos => √(1 + speed (select pos) ^ 2)) coord :=
    (oneDiff.add ((speedDiff.comp coord selectDiff).pow 2)).sqrt (by
      change 1 + speed (select coord) ^ 2 ≠ 0
      positivity)
  let foot := fun pos : Coords 6 => (![pos 0, pos 1, 0, 0, 0, 0] : Coords 6)
  have footDiff : DifferentiableAt ℝ foot coord := by
    apply differentiableAt_pi.mpr
    intro axis
    fin_cases axis <;> simp [foot] <;> fun_prop
  have baseDiff := (FittedPrescribedTubeMultiplier.conversion_regular positive tube (coord := foot coord)
    chamber (by change |(0 : ℝ)| ≤ 1 / 2 ^ 15; norm_num)).comp coord footDiff
  have factorization : conversion data param false = fun pos =>
      √(1 + speed (select pos) ^ 2) * conversion data param true (foot pos) := by
    funext pos
    simp [conversion, foot, speed, select, points]
  rw [factorization]
  exact factorDiff.mul baseDiff

end Cartan.FoldedFittedCenterTubeMultiplier
