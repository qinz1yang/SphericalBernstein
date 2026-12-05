import Cartan.Lib.FoldedGateJacobiEnergy
import Cartan.Lib.FoldedEnergyTesting

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateJacobiJets

open Folded SharpContinuation FoldedContactJetIntegration FoldedChamberHessianFiber
open FoldedContactTestIntegral FoldedContactShiftEnergy FoldedBracketingCoefficients

abbrev Site := ℝ × ℝ
abbrev Ambient := Lp (Vec 3) 2 CylinderTestJets.stripMeasure

def weightedJet (param : ℝ) (sectionMap : Field (Vec 4)) (field : Field ℝ) (site : Site) : Vec 3 :=
  let points := sectionSlice sectionMap
  let cov := slope points param field site
  √(weight points param site) • !₂[field site.1 site.2, cov 0, cov 1]

variable {param : ℝ} {sectionMap : Field (Vec 4)} {field : Field ℝ}

theorem jet_sq (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap)) {site : Site} (hs : site ∈ strip) :
    ‖weightedJet param sectionMap field site‖ ^ 2 = weight (sectionSlice sectionMap) param site *
      (field site.1 site.2 ^ 2 + slopeSq param sectionMap field site.1 site.2) := by
  rw [weightedJet, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (weight_nonneg hp regular hs),
    ← norm_slope sectionMap param field site]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]

theorem jet_measurable (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap)) (smooth : ChamberSmooth field) :
    AEStronglyMeasurable (weightedJet param sectionMap field) CylinderTestJets.stripMeasure := by
  rw [CylinderTestJets.stripMeasure_eq]
  apply ContinuousOn.aestronglyMeasurable _ (MeasurableSet.univ.prod measurableSet_Ioo)
  intro site inside
  apply ContinuousAt.continuousWithinAt
  let points := sectionSlice sectionMap
  let sl := fun arg : Site => measureSlice points param arg.1 arg.2
  have jets := continuous_slice hp regular inside
  have first : ContDiffAt ℝ 1 (Function.uncurry field) site :=
    ((smooth site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).of_le (by simp)
  have axis (index : Fin 2) := (CylinderInteriorPartialJets.axis_regular (order := 0) index first).continuousAt
  have length : (sl site).length ≠ 0 := (regular.2 site.1 site.2 inside.2).2.1.ne'
  have speed : 0 < √(1 + (sl site).speed ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ratio := (continuousAt_const (y := (1 : ℝ))).add (jets.speed.pow 2) |>.sqrt
  have mass := (CylinderTailWeight.mass_continuous hp).continuousAt.comp (continuousAt_fst (p := site))
  have trig : Continuous (fun arg : Site => 3 * Real.cos (3 * arg.2)) := by fun_prop
  have wt : ContinuousAt (weight points param) site := (mass.mul trig.continuousAt).mul (jets.jac.mul ratio)
  have rate := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
  apply wt.sqrt.smul
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
    (f := fun arg : Site => ![field arg.1 arg.2, slope points param field arg 0, slope points param field arg 1])
  apply continuousAt_pi.mpr
  intro index
  fin_cases index
  · exact first.continuousAt
  · exact (axis 1).div jets.length length
  · exact ((rate.mul (axis 0)).sub (jets.drift.mul (axis 1))).div ratio speed.ne'

theorem jet_smul (scale : ℝ) (site : Site) : weightedJet param sectionMap (scale • field) site =
    scale • weightedJet param sectionMap field site := by
  dsimp only [weightedJet]
  rw [show scale • field = fun time label => scale * field time label from rfl, slope_smul, smul_comm scale]
  congr 1
  ext index
  fin_cases index <;> rfl

theorem jet_add {left right : Field ℝ} (hl : ChamberSmooth left) (hr : ChamberSmooth right) {site : Site} (hs : site ∈ strip) :
    weightedJet param sectionMap (left + right) site = weightedJet param sectionMap left site + weightedJet param sectionMap right site := by
  have diff {func : Field ℝ} (smooth : ChamberSmooth func) : DifferentiableAt ℝ (Function.uncurry func) site :=
    ((smooth site hs).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs)).differentiableAt (by simp)
  have axis (index : Fin 2) : derivAxis index (left + right) site.1 site.2 =
      derivAxis index left site.1 site.2 + derivAxis index right site.1 site.2 := by
    simp only [FoldedContactFrameCalculus.partial_eq (diff hl) index, FoldedContactFrameCalculus.partial_eq (diff hr) index,
      FoldedContactFrameCalculus.partial_eq (diff (func := left + right) (hl.add hr)) index]
    change (fderiv ℝ (Function.uncurry left + Function.uncurry right) site) _ = _
    rw [fderiv_add (diff hl) (diff hr)]; rfl
  dsimp only [weightedJet]
  rw [← smul_add]
  congr 1
  ext index
  fin_cases index <;> simp [FoldedContactJetIntegration.slope, normalizedSlope, axis] <;> ring

theorem test_memLp (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap)) (test : chamberTests) :
    MemLp (weightedJet param sectionMap (testField test)) 2 CylinderTestJets.stripMeasure := by
  have sm : ChamberSmooth (testField test) := (CylinderChamberDensity.test_properties test).1.contDiffOn
  apply (memLp_two_iff_integrable_sq_norm (jet_measurable hp regular sm)).2
  apply (energy_integrable hp regular test).congr
  filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
  rw [jet_sq hp regular inside, energy_jet_norm, norm_slope]; rfl

theorem closed_memLp (positive : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth field) (jet : ClosedJet param sectionMap field) :
    MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure := by
  have meas := jet_measurable positive.le geometry.regular smooth
  apply (memLp_two_iff_integrable_sq_norm meas).2
  have massInt := FoldedBracketingRadial.mass_integrable positive small
  have upper := massInt.mul_prod (integrableOn_const (C := (3000 : ℝ)) (s := FoldedBracketingDensity.chamber)
    measure_Ioo_lt_top.ne (μ := volume))
  apply upper.mono' (meas.norm.pow 2)
  filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
  change ‖‖weightedJet param sectionMap field site‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), jet_sq positive.le geometry.regular inside]
  have bound := (FoldedBracketingDensity.density_bounds geometry jet site.1 inside.2).2.1
  have le := mul_le_mul_of_nonneg_left bound (CylinderTailWeight.mass_nonneg positive.le site.1)
  dsimp only [FoldedBracketingDensity.density] at le
  simpa only [weight, mul_assoc] using le

theorem bounded_memLp (positive : 0 < param) (small : param ≤ 1) (geometry : Bounds param sectionMap)
    (smooth : ChamberSmooth field) {bound : ℝ} (jet : JetBound param sectionMap field bound bound) :
    MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure := by
  obtain ⟨scale, pos, scaled⟩ := FoldedGateJacobiTesting.exists_closedJet_smul jet
  have sm : ChamberSmooth (scale • field) := contDiffOn_const.mul smooth
  have mem := (closed_memLp positive small geometry sm scaled).const_smul scale⁻¹
  apply mem.ae_eq <| Eventually.of_forall fun site => ?_
  change scale⁻¹ • weightedJet param sectionMap (scale • field) site = _
  rw [jet_smul, inv_smul_smul₀ pos.ne']

theorem jet_norm_sq (hp : 0 ≤ param) (regular : Regular (sectionSlice sectionMap))
    (mem : MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure) :
    ‖mem.toLp _‖ ^ 2 = energySq param sectionMap field := by
  let density := fun site : Site => ‖weightedJet param sectionMap field site‖ ^ 2
  have finite := (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).1 mem
  have equal : energySq param sectionMap field = chamber density := by
    unfold energySq chamber
    apply integral_congr_ae
    filter_upwards [] with time
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro label inside
    dsimp only [density]
    rw [jet_sq hp regular (show (time, label) ∈ strip from ⟨trivial, inside⟩)]
    simp only [weight, massRatio, MovingWindowForms.radialMass]; ring
  rw [equal, chamber_eq finite, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mem.coeFn_toLp] with site he
  rw [he, real_inner_self_eq_norm_sq]

end Cartan.FoldedGateJacobiJets
