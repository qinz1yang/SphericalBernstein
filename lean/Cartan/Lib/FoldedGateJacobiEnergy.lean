import Cartan.Lib.FoldedBracketingDensity
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.FoldedContactJetIntegration
import Cartan.Lib.FoldedGateJacobiTesting

noncomputable section

open Set MeasureTheory Filter Real
open scoped ContDiff Topology

namespace Cartan.FoldedGateJacobiEnergy

open Folded SharpContinuation FoldedBracketingCoefficients FoldedBracketingDensity
open FoldedContactJetIntegration MovingWindowForms CylinderTailWeight

variable {param : ℝ} {sectionMap : Field (Vec 4)} {speed : Field ℝ}

theorem slopeSq_smul (scale : ℝ) (time label : ℝ) :
    slopeSq param sectionMap (scale • speed) time label = scale ^ 2 * slopeSq param sectionMap speed time label := by
  rw [← norm_slope sectionMap param (scale • speed) (time, label),
    ← norm_slope sectionMap param speed (time, label),
    show scale • speed = fun time label => scale * speed time label from rfl, slope_smul, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

theorem energySq_smul (scale : ℝ) :
    energySq param sectionMap (scale • speed) = scale ^ 2 * energySq param sectionMap speed := by
  unfold energySq
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with time
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro label _
  simp only [Pi.smul_apply, smul_eq_mul, slopeSq_smul]
  ring

theorem closed_labels_of_interior
    (cont : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → speed time (-label) = -speed time label)
    (vanish : ∀ time label, label ∈ chamber → speed time label = 0) :
    ∀ time label, label ∈ labels → speed time label = 0 := by
  intro time label inside
  have width : 0 < π / 6 := by positivity
  have incl : Icc (0 : ℝ) (π / 6) ⊆ labels := fun ang ha => ⟨(neg_nonpos.mpr width.le).trans ha.1, ha.2⟩
  have slice : ContinuousOn (speed time) (Icc 0 (π / 6)) :=
    cont.comp (Continuous.prodMk_right time).continuousOn (fun ang ha => ⟨trivial, incl ha⟩)
  have positive : EqOn (speed time) (fun _ => 0) chamber := fun ang ha => vanish time ang ha
  have closed := positive.of_subset_closure slice continuousOn_const Ioo_subset_Icc_self
    (show Icc (0 : ℝ) (π / 6) ⊆ closure chamber by rw [closure_Ioo width.ne])
  by_cases sign : 0 ≤ label
  · exact closed ⟨sign, inside.2⟩
  · have back : -label ∈ Icc (0 : ℝ) (π / 6) := ⟨by linarith, neg_le.mp inside.1⟩
    have reflected := odd time label inside
    rw [closed back] at reflected
    linarith

theorem closed_jet_zero_on_interior (positive : 0 < param) (small : param ≤ 1)
    (geometry : Bounds param sectionMap) (smooth : ChamberSmooth speed) (jet : ClosedJet param sectionMap speed)
    (zero : energySq param sectionMap speed = 0) : ∀ time label, label ∈ chamber → speed time label = 0 := by
  have int := total_integrable positive geometry smooth jet (FoldedBracketingRadial.mass_integrable positive small)
  rw [energy_eq] at zero
  have outer := (integral_eq_zero_iff_of_nonneg (fun time => mul_nonneg (mass_nonneg positive.le time)
    (slice_nonneg geometry jet time)) int).mp zero
  have good : ∀ᵐ time : ℝ, ∀ label ∈ chamber, speed time label = 0 := by
    filter_upwards [outer] with time htime
    have mass : 0 < radialMass param time := div_pos (weight_pos positive.le time)
      (lt_of_lt_of_le zero_lt_one (rate_ge_one positive.le time))
    have clean : sliceIntegral param sectionMap speed time = 0 := (mul_eq_zero.mp htime).resolve_left mass.ne'
    have finite : IntegrableOn (density param sectionMap speed time) chamber :=
      (section_integrable positive geometry smooth jet time).1.mono_set Ioo_subset_Ioc_self
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono (fun ang ha => (density_bounds geometry jet time ha).1)) finite).mp clean
    have everywhere := Measure.eqOn_open_of_ae_eq ae isOpen_Ioo (section_cont positive geometry smooth time) continuousOn_const
    intro label inside
    obtain ⟨_, length, gaps⟩ := geometry.regular.2 time label inside
    have jac : 0 < (measureSlice (sectionSlice sectionMap) param time label).jac :=
      div_pos (mul_pos length (Finset.prod_pos fun index _ => gaps index)) (cos_positive inside)
    have massPos : 0 < FoldedChamberHessianFiber.massRatio (measureSlice (sectionSlice sectionMap) param time label) :=
      mul_pos jac (Real.sqrt_pos.mpr (by positivity))
    have vanish := everywhere inside
    change (3 * cos (3 * label)) * _ * (speed time label ^ 2 + slopeSq param sectionMap speed time label) = 0 at vanish
    have sumZero := (mul_eq_zero.mp vanish).resolve_left (mul_pos (mul_pos (by norm_num) (cos_positive inside)) massPos).ne'
    nlinarith only [sumZero, slope_nonnegative (param := param) (sectionMap := sectionMap) (height := speed) time label,
      sq_nonneg (speed time label)]
  intro time label inside
  have cont : Continuous (fun radial => speed radial label) :=
    continuous_iff_continuousAt.mpr fun radial =>
      (smooth.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (radial, label) ∈ univ ×ˢ chamber from ⟨trivial, inside⟩))).comp
          (f := fun radial : ℝ => (radial, label)) (Continuous.prodMk_left label).continuousAt
  exact congrFun (Measure.eq_of_ae_eq (good.mono (fun _ ht => ht label inside)) cont continuous_const) time

theorem bounded_jet_zero_of_energy_zero (positive : 0 < param) (small : param ≤ 1)
    (geometry : Bounds param sectionMap) (smooth : ChamberSmooth speed)
    (cont : ContinuousOn (Function.uncurry speed) (univ ×ˢ labels))
    (odd : ∀ time label, label ∈ labels → speed time (-label) = -speed time label)
    {bound : ℝ} (jet : JetBound param sectionMap speed bound bound) (zero : energySq param sectionMap speed = 0) :
    ∀ time label, label ∈ labels → speed time label = 0 := by
  obtain ⟨scale, pos, scaled⟩ := FoldedGateJacobiTesting.exists_closedJet_smul jet
  have sqZero : energySq param sectionMap (scale • speed) = 0 := by rw [energySq_smul, zero, mul_zero]
  have smoothScaled : ChamberSmooth (scale • speed) := contDiffOn_const.mul smooth
  have vanish := closed_jet_zero_on_interior positive small geometry smoothScaled scaled sqZero
  apply closed_labels_of_interior cont odd
  intro time label inside
  exact (mul_eq_zero.mp (vanish time label inside)).resolve_left pos.ne'

end Cartan.FoldedGateJacobiEnergy
