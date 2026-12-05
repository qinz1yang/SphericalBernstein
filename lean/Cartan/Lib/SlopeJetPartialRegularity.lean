import Cartan.Lib.PhysicalSlopeCharts

noncomputable section

open Cartan.DivergenceJets InnerProductSpace
open scoped InnerProductSpace

namespace Cartan.SlopeJetPartialRegularity

variable {dim : ℕ}

def slopeGradient (area : Jet dim → ℝ) (jet : Jet dim) : Vec dim :=
  gradient (fun slope => area (jet.1, jet.2.1, slope)) jet.2.2

def heightDerivative (area : Jet dim → ℝ) (jet : Jet dim) : ℝ :=
  deriv (fun value => area (jet.1, value, jet.2.2)) jet.2.1

theorem slopeGradient_regular {area : Jet dim → ℝ} {jet : Jet dim}
    (ha : ContDiffAt ℝ 2 area jet) : ContDiffAt ℝ 1 (slopeGradient area) jet := by
  apply (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp jet
  apply ContDiffAt.fderiv (n := 2) (f := fun (point : Jet dim) slope => area (point.1, point.2.1, slope))
  · exact ha.comp (f := fun arg : Jet dim × Vec dim => (arg.1.1, arg.1.2.1, arg.2)) _ (by fun_prop)
  · fun_prop
  · norm_num

theorem heightDerivative_regular {area : Jet dim → ℝ} {jet : Jet dim}
    (ha : ContDiffAt ℝ 2 area jet) : ContDiffAt ℝ 1 (heightDerivative area) jet := by
  have hd : ContDiffAt ℝ 1 (fun point : Jet dim =>
      fderiv ℝ (fun value => area (point.1, value, point.2.2)) point.2.1) jet := by
    apply ContDiffAt.fderiv (n := 2) (f := fun (point : Jet dim) value => area (point.1, value, point.2.2))
    · exact ha.comp (f := fun arg : Jet dim × ℝ => (arg.1.1, arg.2, arg.1.2.2)) _ (by fun_prop)
    · fun_prop
    · norm_num
  exact hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem coefficients_regular {area : Jet dim → ℝ} {jet : Jet dim} (time : ℝ)
    (ha : ContDiffAt ℝ 2 area jet) (hz : ContDiffAt ℝ 2 area (jet.1, 0, 0)) :
    ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => slopeGradient area pair.2 -
      (1 - pair.1) • slopeGradient area (pair.2.1, 0, 0)) (time, jet) ∧
    ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => heightDerivative area pair.2 -
      (1 - pair.1) * heightDerivative area (pair.2.1, 0, 0)) (time, jet) := by
  have zero_jet : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => (pair.2.1, (0 : ℝ), (0 : Vec dim))) (time, jet) := by fun_prop
  have time_reg : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => 1 - pair.1) (time, jet) := by fun_prop
  have grad : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => slopeGradient area pair.2) (time, jet) :=
    (slopeGradient_regular ha).comp (f := Prod.snd) (time, jet) contDiffAt_snd
  have height : ContDiffAt ℝ 1 (fun pair : ℝ × Jet dim => heightDerivative area pair.2) (time, jet) :=
    (heightDerivative_regular ha).comp (f := Prod.snd) (time, jet) contDiffAt_snd
  have grad_zero := (slopeGradient_regular hz).comp (f := fun pair : ℝ × Jet dim => (pair.2.1, 0, 0)) (time, jet) zero_jet
  have height_zero := (heightDerivative_regular hz).comp (f := fun pair : ℝ × Jet dim => (pair.2.1, 0, 0)) (time, jet) zero_jet
  exact ⟨grad.sub (time_reg.smul grad_zero), height.sub (time_reg.mul height_zero)⟩

theorem deriv_twice_line {area : Vec dim → ℝ} (regular : ∀ slope, ContDiffAt ℝ 2 area slope)
    (slope direction : Vec dim) :
    deriv (deriv (fun time : ℝ => area (slope + time • direction))) 0 =
      ⟪direction, fderiv ℝ (gradient area) slope direction⟫_ℝ := by
  let line := fun time : ℝ => slope + time • direction
  have line_deriv (time : ℝ) : HasDerivAt line direction time := by
    have hd : HasDerivAt line (0 + (1 : ℝ) • direction) time :=
      (hasDerivAt_const time slope).add ((hasDerivAt_id time).smul_const direction)
    simpa only [zero_add, one_smul] using hd
  have first_eq : deriv (fun time => area (line time)) =
      fun time => ⟪direction, gradient area (line time)⟫_ℝ := by
    funext time
    rw [real_inner_comm, inner_gradient_left]
    exact (((regular _).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt time (line_deriv time)).deriv
  change deriv (deriv (fun time => area (line time))) 0 = _
  rw [first_eq]
  have hg : ContDiffAt ℝ 1 (gradient area) (line 0) :=
    (toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      ((regular _).fderiv_right (m := 1) (by norm_num))
  have hd := (hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (line_deriv 0)
  have hfinal : HasDerivAt (fun time => ⟪direction, gradient area (line time)⟫_ℝ)
      ⟪direction, fderiv ℝ (gradient area) (line 0) direction⟫_ℝ 0 :=
    (innerSL ℝ direction).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [line, zero_smul, add_zero] using hfinal.deriv

end Cartan.SlopeJetPartialRegularity
