import Mathlib

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Cartan

theorem regularLevelTestCurve {Space Target : Type*}
    [NormedAddCommGroup Space] [NormedSpace ℝ Space] [CompleteSpace Space]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] [FiniteDimensional ℝ Target]
    {constraint : Space → Target} {point velocity : Space} {linear : Space →L[ℝ] Target}
    (smooth : ContDiffAt ℝ 2 constraint point) (differential : HasFDerivAt constraint linear point)
    (full : linear.range = ⊤) (tangent : linear velocity = 0) :
    ∃ curve : ℝ → Space, curve 0 = point ∧ ContDiffAt ℝ 2 curve 0 ∧
      HasDerivAt curve velocity 0 ∧ ∀ᶠ time in 𝓝 0, constraint (curve time) = constraint point := by
  let := FiniteDimensional.complete ℝ Target
  have strict : HasStrictFDerivAt constraint linear point := by
    rw [← differential.fderiv]
    exact smooth.hasStrictFDerivAt (by norm_num)
  let complement := linear.ker_closedComplemented_of_finiteDimensional_range
  let data := strict.implicitFunctionDataOfComplemented constraint linear full complement
  let direction : linear.ker := ⟨velocity, tangent⟩
  let line := fun time : ℝ => time • direction
  have base : line 0 = 0 := zero_smul _ _
  have slope : HasDerivAt line direction 0 := by
    simpa [line] using (hasDerivAt_id (0 : ℝ)).smul_const direction
  let chart := strict.implicitFunctionOfComplemented constraint linear full complement (constraint point)
  have chartBase : chart 0 = point := strict.implicitFunctionOfComplemented_apply_image full complement
  have chartDeriv : HasFDerivAt chart linear.ker.subtypeL 0 :=
    (strict.to_implicitFunctionOfComplemented full complement).hasFDerivAt
  have rightSmooth : ContDiffAt ℝ 2 data.rightFun point := by
    change ContDiffAt ℝ 2 (fun pos => Classical.choose complement (pos - point)) point
    fun_prop
  have chartSmooth : ContDiffAt ℝ 2 data.implicitFunction.uncurry (constraint point, 0) := by
    have regular := data.contDiffAt_implicitFunction smooth rightSmooth (by norm_num)
    simpa [data, ImplicitFunctionData.prodFun, HasStrictFDerivAt.implicitFunctionDataOfComplemented]
      using regular
  let args := fun time => (constraint point, line time)
  have argsSmooth : ContDiffAt ℝ 2 args 0 := contDiffAt_const.prodMk (by dsimp [line]; fun_prop)
  have argsBase : args 0 = (constraint point, 0) := by simp [args, base]
  refine ⟨chart ∘ line, by simp [base, chartBase], ?_, ?_, ?_⟩
  · rw [← argsBase] at chartSmooth
    exact chartSmooth.comp 0 argsSmooth
  · exact chartDeriv.comp_hasDerivAt_of_eq 0 slope base.symm
  · have tends : Tendsto args (𝓝 0) (𝓝 (constraint point, 0)) := argsBase ▸ argsSmooth.continuousAt
    exact tends.eventually (strict.map_implicitFunctionOfComplemented_eq full complement)

theorem localMax_secondDerivative_nonpos {field : ℝ → ℝ} {point : ℝ}
    (maximum : IsLocalMax field point) (regular : ContinuousAt field point) :
    deriv (deriv field) point ≤ 0 := by
  by_contra! positive
  have minimum := isLocalMin_of_deriv_deriv_pos positive maximum.deriv_eq_zero regular
  have flat : field =ᶠ[𝓝 point] fun _ => field point := by
    filter_upwards [maximum, minimum] with nearby upper lower
    exact le_antisymm upper lower
  have zero := flat.deriv.deriv_eq
  exact (ne_of_gt positive) (by simpa using zero)

end Cartan
