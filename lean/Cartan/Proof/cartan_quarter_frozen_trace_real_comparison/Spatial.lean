import Cartan.Defs

noncomputable section

open Filter Set
open scoped Topology

namespace Cartan.Proof.QuarterTraceRealComparison

private theorem slice_differentiable {field : Field ℝ} {radial angularSq : ℝ}
    (regular : DifferentiableAt ℝ (fun point : ℝ × ℝ => field point.1 point.2)
      (radial, angularSq)) :
    DifferentiableAt ℝ (fun arg => field arg angularSq) radial ∧
      DifferentiableAt ℝ (field radial) angularSq :=
  ⟨DifferentiableAt.comp (g := fun point : ℝ × ℝ => field point.1 point.2)
      (f := fun arg : ℝ => (arg, angularSq)) radial regular
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) radial angularSq).differentiableAt,
   DifferentiableAt.comp (g := fun point : ℝ × ℝ => field point.1 point.2)
      (f := fun arg : ℝ => (radial, arg)) angularSq regular
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) radial angularSq).differentiableAt⟩

theorem norm_traceGrad_cast {frozen : Field ℂ} {field : Field ℝ} {radial angularSq : ℝ}
    (inside : unitSquare radial angularSq)
    (agree : ∀ first second, unitSquare first second → frozen first second = (field first second : ℂ))
    (regular : DifferentiableAt ℝ (fun point : ℝ × ℝ => field point.1 point.2)
      (radial, angularSq)) :
    ‖traceGrad frozen radial angularSq‖ = ‖traceGrad field radial angularSq‖ := by
  obtain ⟨firstDiff, secondDiff⟩ := slice_differentiable regular
  have firstLocal : (fun arg => frozen arg angularSq) =ᶠ[𝓝 radial]
      fun arg => (field arg angularSq : ℂ) := by
    filter_upwards [Ioo_mem_nhds inside.1.1 inside.1.2] with arg harg
    exact agree arg angularSq ⟨harg, inside.2⟩
  have secondLocal : frozen radial =ᶠ[𝓝 angularSq] fun arg => (field radial arg : ℂ) := by
    filter_upwards [Ioo_mem_nhds inside.2.1 inside.2.2] with arg harg
    exact agree radial arg ⟨inside.1, harg⟩
  have firstEq : derivAxis 0 frozen radial angularSq = Complex.ofReal (derivAxis 0 field radial angularSq) :=
    (firstDiff.hasDerivAt.ofReal_comp.congr_of_eventuallyEq firstLocal).deriv
  have secondEq : derivAxis 1 frozen radial angularSq = Complex.ofReal (derivAxis 1 field radial angularSq) :=
    (secondDiff.hasDerivAt.ofReal_comp.congr_of_eventuallyEq secondLocal).deriv
  have entry (index : Fin 2) : traceGrad frozen radial angularSq index =
      (traceGrad field radial angularSq index : ℂ) := by
    fin_cases index <;> simp [traceGrad, agree radial angularSq inside, firstEq, secondEq,
      Complex.real_smul, smul_eq_mul] <;> ring
  simp only [EuclideanSpace.norm_eq, entry, Complex.norm_real]

def ratioGradient (ratio : Field ℝ) (radial angularSq : ℝ) : Vec 2 :=
  !₂[2 * radial * √((1 - radial) * angularSq) * derivAxis 0 ratio radial angularSq,
     6 * angularSq * √(1 - angularSq) * derivAxis 1 ratio radial angularSq]

theorem traceGrad_product {ratio field : Field ℝ} {radial angularSq : ℝ}
    (ratioDiff : DifferentiableAt ℝ (fun point : ℝ × ℝ => ratio point.1 point.2)
      (radial, angularSq))
    (fieldDiff : DifferentiableAt ℝ (fun point : ℝ × ℝ => field point.1 point.2)
      (radial, angularSq)) :
    traceGrad (fun first second => ratio first second * field first second) radial angularSq =
      ratio radial angularSq • traceGrad field radial angularSq +
      field radial angularSq • ratioGradient ratio radial angularSq := by
  obtain ⟨ratioFirst, ratioSecond⟩ := slice_differentiable ratioDiff
  obtain ⟨fieldFirst, fieldSecond⟩ := slice_differentiable fieldDiff
  ext index
  fin_cases index <;>
    simp [traceGrad, ratioGradient, derivAxis, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      deriv_fun_mul ratioFirst fieldFirst, deriv_fun_mul ratioSecond fieldSecond] <;> ring

end Cartan.Proof.QuarterTraceRealComparison
