import Cartan.Lib.PhysicalSecantHessianLimit
import Cartan.Lib.SmoothIntegralWallDivision
import Cartan.Lib.PhysicalJetWeakEquation

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalSecantDivergence

open DivergenceJets PhysicalSecantHessianLimit

variable {dim : ℕ} {inner outer : Set (Space dim)} {step : ℝ} {direction : Space dim}

def average {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : Space dim → Target) (direction : Space dim) (step : ℝ) (point : Space dim) :=
  step⁻¹ • ∫ offset in (0 : ℝ)..step, field (point + offset • direction)

theorem average_regular {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Space dim → Target} (innerOpen : IsOpen inner) (outerOpen : IsOpen outer) (positive : 0 < step)
    (strip : ∀ point ∈ inner, ∀ offset ∈ Icc 0 step, point + offset • direction ∈ outer)
    (regular : ContDiffOn ℝ 1 field outer) : ContDiffOn ℝ 1 (average field direction step) inner := by
  let shift := fun pair : Space dim × ℝ => pair.1 + pair.2 • direction
  have shiftReg : ContDiff ℝ 1 shift := contDiff_fst.add (contDiff_snd.smul contDiff_const)
  have integrated := Polar.contDiffOn_integral_of_isCompact (1 : ℕ∞) (K := Icc 0 step) isCompact_Icc volume
    innerOpen (outerOpen.preimage shiftReg.continuous) (fun pair mem => strip pair.1 mem.1 pair.2 mem.2)
    (regular.comp shiftReg.contDiffOn (mapsTo_preimage _ _))
  apply (integrated.const_smul step⁻¹).congr
  intro point _
  simp only [average, intervalIntegral.integral_of_le positive.le, integral_Icc_eq_integral_Ioc,
    Function.comp_apply, shift]

theorem average_along_line {field : Space dim → ℝ} {point : Space dim} (outerOpen : IsOpen outer)
    (positive : 0 < step) (strip : ∀ offset ∈ Icc 0 step, point + offset • direction ∈ outer)
    (regular : ContinuousOn field outer) :
    HasDerivAt (fun offset : ℝ => average field direction step (point + offset • direction))
      (difference field direction step point) 0 := by
  let line := fun offset : ℝ => point + offset • direction
  let scalar := field ∘ line
  let window := line ⁻¹' outer
  have lineCont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have openWindow : IsOpen window := outerOpen.preimage lineCont
  have cont : ContinuousOn scalar window := regular.comp lineCont.continuousOn (mapsTo_preimage _ _)
  have atZero := openWindow.mem_nhds (strip 0 (left_mem_Icc.mpr positive.le))
  have atStep := openWindow.mem_nhds (strip step (right_mem_Icc.mpr positive.le))
  have integ : IntervalIntegrable scalar volume 0 step :=
    (cont.mono (fun offset member => strip offset member)).intervalIntegrable_of_Icc positive.le
  have endpoints := intervalIntegral.integral_hasFDerivAt integ
    (cont.stronglyMeasurableAtFilter openWindow _ (mem_of_mem_nhds atZero))
    (cont.stronglyMeasurableAtFilter openWindow _ (mem_of_mem_nhds atStep)) (cont.continuousAt atZero)
    (cont.continuousAt atStep)
  have move : HasDerivAt (fun shift : ℝ => (shift, step + shift)) (1, 1) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_id 0).const_add step)
  have endpoints' : HasFDerivAt (fun pair : ℝ × ℝ => ∫ offset in pair.1..pair.2, scalar offset)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (scalar step) -
       (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (scalar 0)) (0, step + 0) := by simpa using endpoints
  have deriv := (endpoints'.comp_hasDerivAt 0 move).const_mul step⁻¹
  have deriv' : HasDerivAt (fun shift : ℝ => step⁻¹ • ∫ offset in shift..(step + shift), scalar offset)
      (difference field direction step point) 0 := by
    simpa [difference, scalar, line, Pi.smul_apply, Function.comp_def] using deriv
  apply deriv'.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro shift
  unfold average
  apply congrArg (fun integral : ℝ => step⁻¹ • integral)
  simpa only [zero_add] using (calc
    (∫ offset in (0 : ℝ)..step, field (point + shift • direction + offset • direction)) =
        ∫ offset in (0 : ℝ)..step, scalar (offset + shift) := by
          apply intervalIntegral.integral_congr
          intro offset _
          change field _ = field (point + (offset + shift) • direction)
          congr 1
          rw [add_smul]
          abel
    _ = _ := intervalIntegral.integral_comp_add_right scalar shift)

theorem secant_weak {field : Space dim → Space dim} {source : Space dim → ℝ}
    (innerOpen : IsOpen inner) (outerOpen : IsOpen outer) (positive : 0 < step)
    (strip : ∀ point ∈ inner, ∀ offset ∈ Icc 0 step, point + offset • direction ∈ outer)
    (fieldReg : ContDiffOn ℝ 1 field outer) (sourceReg : ContDiffOn ℝ 1 source outer)
    (equation : ∀ point ∈ outer, fieldDivergence field point = source point)
    {test : Space dim → ℝ} (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ inner) :
    (∫ point in inner, fderiv ℝ test point
      (difference field direction step point - average source direction step point • direction)) = 0 := by
  have base (point) (member : point ∈ inner) : point ∈ outer := by simpa using strip point member 0 (left_mem_Icc.mpr positive.le)
  have shifted (point) (member : point ∈ inner) := strip point member step (right_mem_Icc.mpr positive.le)
  have avgReg := average_regular innerOpen outerOpen positive strip sourceReg
  have secReg : ContDiffOn ℝ 1 (difference field direction step) inner :=
    ((fieldReg.comp (contDiffOn_id.add contDiffOn_const) shifted).sub (fieldReg.mono base)).const_smul step⁻¹
  let residual := fun point => difference field direction step point - average source direction step point • direction
  have resReg : ContDiffOn ℝ 1 residual inner := secReg.sub (avgReg.smul contDiffOn_const)
  change (∫ point in inner, fderiv ℝ test point (residual point)) = 0
  rw [fieldDivergence_weak innerOpen resReg testReg compact inside]
  suffices zero : ∀ point ∈ inner, fieldDivergence residual point = 0 by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) innerOpen.measurableSet (fun point hp => by rw [zero point hp, zero_mul])]
    simp
  intro point member
  have diff (loc) (h : loc ∈ outer) := (fieldReg.contDiffAt (outerOpen.mem_nhds h)).differentiableAt one_ne_zero
  have avgDiff := (avgReg.contDiffAt (innerOpen.mem_nhds member)).differentiableAt one_ne_zero
  have along := avgDiff.hasFDerivAt.hasLineDerivAt direction
  have avgValue : fderiv ℝ (average source direction step) point direction = difference source direction step point :=
    along.unique (average_along_line outerOpen positive (strip point member) sourceReg.continuousOn)
  have derivative := ((secReg.contDiffAt (innerOpen.mem_nhds member)).differentiableAt one_ne_zero).hasFDerivAt.sub
    (avgDiff.hasFDerivAt.smul_const direction)
  have components (index : Fin dim) : (fderiv ℝ residual point (axis index)) index =
      step⁻¹ * ((fderiv ℝ field (point + step • direction) (axis index)) index - (fderiv ℝ field point (axis index)) index) -
        direction index * fderiv ℝ (average source direction step) point (axis index) := by
    rw [show fderiv ℝ residual point = _ from derivative.fderiv, fderiv_difference (diff _ (base point member)) (diff _ (shifted point member))]
    simp [difference, PiLp.sub_apply, PiLp.smul_apply, mul_comm]
  simp only [fieldDivergence, components, Finset.sum_sub_distrib, ← Finset.mul_sum, ← eval_eq_sum_axis]
  change step⁻¹ * (fieldDivergence field (point + step • direction) - fieldDivergence field point) - _ = 0
  rw [equation _ (shifted point member), equation _ (base point member), avgValue]
  exact sub_self _

end Cartan.PhysicalSecantDivergence
