import Cartan.Lib.FoldedGateJacobiMixedArea
import Cartan.Lib.FoldedGateJacobiCore

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedGateJacobiCenterForm

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedGateJacobiJets
open FoldedGateJacobiFiber FoldedGateJacobiAreaState FoldedGateJacobiAreaTesting FoldedGateJacobiMixedArea
open FoldedGateJacobiCore FoldedContactJetIntegration FoldedEnergyTesting

abbrev Block := Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ

def block (points : Field (Vec 3)) (param : ℝ) (site : Site) : Block := hessian (coefficients points param site) 0

theorem center_regular (data : Data) : regularAt data 0 := by simp [regularAt]

theorem coeff_in_ball {fiber : Fiber} (budget : fiber.WithinBudget) : params fiber ∈ Metric.closedBall 0 10 := by
  obtain ⟨curve, speed, gradient⟩ := budget
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖fiber.curv‖ (max ‖fiber.speed‖ ‖fiber.gradient‖) ≤ 10
  refine max_le ?_ (max_le ?_ (gradient.trans (by norm_num)))
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)).2
    intro idx
    have entry := Finset.single_le_sum (f := fun i => fiber.curv i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ idx)
    exact abs_le_of_sq_le_sq (by linarith only [entry, curve]) (by norm_num)
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    have sq := (Real.sqrt_le_iff.mp speed).2
    linarith only [sq]

private theorem continuous_center : Continuous (fun data : Data => hessian data 0) :=
  continuous_iff_continuousAt.mpr fun data =>
    (hessian_smooth (center_regular data)).continuousAt.comp (f := fun coeff : Data => (coeff, 0))
      (continuousAt_id.prodMk continuousAt_const)

theorem uniform_block : ∃ bound : ℝ, 0 ≤ bound ∧ ∀ fiber : Fiber, fiber.WithinBudget → ‖hessian (params fiber) 0‖ ≤ bound := by
  have normCont := (continuous_norm (E := Block)).comp continuous_center
  obtain ⟨upper, estimate⟩ := (isCompact_closedBall (0 : Data) 10).bddAbove_image normCont.continuousOn
  exact ⟨max 0 upper, le_max_left .., fun fiber budget => (estimate ⟨_, coeff_in_ball budget, rfl⟩).trans (le_max_right ..)⟩

variable {points : Field (Vec 3)} {param : ℝ} {bound : ℝ}

def pointPair (points : Field (Vec 3)) (param : ℝ) (left right : Ambient) (site : Site) : ℝ :=
  block points param site (left site) (right site)

def pair (points : Field (Vec 3)) (param : ℝ) (left right : Ambient) :=
  ∫ site, pointPair points param left right site ∂CylinderTestJets.stripMeasure

theorem point_bound (left right : Ambient) {site : Site} (cap : ‖block points param site‖ ≤ bound) :
    ‖pointPair points param left right site‖ ≤ bound * (‖left site‖ * ‖right site‖) := by
  let matrix := block points param site
  exact ((matrix (left site)).le_opNorm _).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((matrix.le_opNorm _).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))) (norm_nonneg _))

private theorem continuous_evaluation : Continuous (fun arg : Data × Vec 3 × Vec 3 => hessian arg.1 0 arg.2.1 arg.2.2) := by
  have matrix : Continuous (fun arg : Data × Vec 3 × Vec 3 => hessian arg.1 0) := continuous_center.comp continuous_fst
  have left : Continuous (fun arg : Data × Vec 3 × Vec 3 => arg.2.1) := continuous_fst.comp continuous_snd
  have right : Continuous (fun arg : Data × Vec 3 × Vec 3 => arg.2.2) := continuous_snd.comp continuous_snd
  exact (matrix.clm_apply left).clm_apply right

theorem point_integrable (hp : 0 ≤ param) (regular : Regular points) (cap : ∀ site ∈ strip, ‖block points param site‖ ≤ bound)
    (left right : Ambient) : Integrable (pointPair points param left right) CylinderTestJets.stripMeasure := by
  have coeffMeas : AEStronglyMeasurable (coefficients points param) CylinderTestJets.stripMeasure := by
    rw [CylinderTestJets.stripMeasure_eq]
    apply ContinuousOn.aestronglyMeasurable _ (MeasurableSet.univ.prod measurableSet_Ioo)
    intro site inside
    exact (coefficients_cont hp regular inside).continuousWithinAt
  have joint := coeffMeas.prodMk ((Lp.aestronglyMeasurable left).prodMk (Lp.aestronglyMeasurable right))
  have meas := continuous_evaluation.comp_aestronglyMeasurable joint
  have product : Integrable (fun site => ‖left site‖ * ‖right site‖) CylinderTestJets.stripMeasure :=
    (Lp.memLp left).norm.integrable_mul (Lp.memLp right).norm
  exact (product.const_mul bound).mono' (f := pointPair points param left right) meas
    (CylinderTestJets.ae_mem_strip.mono fun site inside => point_bound left right (cap site inside))

theorem pair_symm (left right : Ambient) : pair points param left right = pair points param right left := by
  apply integral_congr_ae
  exact Eventually.of_forall fun site => hessian_symm (center_regular _) _ _

theorem pair_add_left (hp : 0 ≤ param) (regular : Regular points) (cap : ∀ site ∈ strip, ‖block points param site‖ ≤ bound)
    (left middle right : Ambient) : pair points param (left + middle) right = pair points param left right + pair points param middle right := by
  unfold pair
  rw [← integral_add (point_integrable hp regular cap left right) (point_integrable hp regular cap middle right)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add left middle] with site eqn
  simp only [pointPair, eqn, Pi.add_apply, map_add, add_apply]

theorem pair_smul_left (scale : ℝ) (left right : Ambient) : pair points param (scale • left) right = scale • pair points param left right := by
  unfold pair
  rw [smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul scale left] with site eqn
  simp only [pointPair, eqn, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]

def bilin (hp : 0 ≤ param) (regular : Regular points) (cap : ∀ site ∈ strip, ‖block points param site‖ ≤ bound) :
    LinearMap.BilinForm ℝ Ambient := LinearMap.mk₂ ℝ (pair points param) (pair_add_left hp regular cap) pair_smul_left
      (fun left middle right => by rw [pair_symm, pair_add_left hp regular cap, pair_symm middle, pair_symm right])
      (fun scale left right => by rw [pair_symm, pair_smul_left, pair_symm right])

theorem bounded_form (hp : 0 ≤ param) (regular : Regular points) (nonneg : 0 ≤ bound) (cap : ∀ site ∈ strip, ‖block points param site‖ ≤ bound)
    (left right : Ambient) : ‖pair points param left right‖ ≤ bound * ‖left‖ * ‖right‖ := by
  have integral := norm_integral_le_of_norm_le (((Lp.memLp left).norm.integrable_mul (Lp.memLp right).norm).const_mul bound)
    (CylinderTestJets.ae_mem_strip.mono fun site inside => point_bound left right (cap site inside))
  rw [integral_const_mul] at integral
  apply integral.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ nonneg
  simpa only [Lp.toLp_coeFn, Pi.mul_apply] using FoldedGateJacobiMixedVolume.norms_product_bound (Lp.memLp left) (Lp.memLp right)

def form (hp : 0 ≤ param) (regular : Regular points) (nonneg : 0 ≤ bound) (cap : ∀ site ∈ strip, ‖block points param site‖ ≤ bound) :
    Ambient →L[ℝ] Ambient →L[ℝ] ℝ := (bilin hp regular cap).mkContinuous₂ bound (bounded_form hp regular nonneg cap)

theorem represents {sectionMap : Field (Vec 4)} {field : Field ℝ} (hp : 0 < param) (regular : Regular (sectionSlice sectionMap))
    (smooth : ChamberSmooth field) (finite : MemLp (weightedJet param sectionMap field) 2 CylinderTestJets.stripMeasure) (test : chamberTests) :
    pair (sectionSlice sectionMap) param (finite.toLp _) (testJet hp.le regular test) = centerPairing param sectionMap field test := by
  have zeroSmooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have pos : StretchPositive param sectionMap (0 : Field ℝ) := by intro _ _ _; simp
  have centerEq : centerPairing param sectionMap field test = FoldedGateJacobiTesting.areaPairing param sectionMap 0 field test := by
    simp [centerPairing, FoldedGateJacobiTesting.areaPairing]
  rw [centerEq, pairing_eq hp regular zeroSmooth smooth test pos]
  apply integral_congr_ae
  filter_upwards [CylinderTestJets.ae_mem_strip, finite.coeFn_toLp, (test_memLp hp.le regular test).coeFn_toLp] with site inside left right
  let points := sectionSlice sectionMap
  let mass := weight points param site
  let matrix := block points param site
  have hw : 0 ≤ mass := weight_nonneg hp.le regular inside
  change matrix (finite.toLp _ site) ((test_memLp hp.le regular test).toLp _ site) = _
  rw [left, right, mixedTerm, state_of_zero]
  change matrix (√mass • state points param field site) (√mass • state points param (testField test) site) = mass * matrix _ _
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hw]
  rfl

theorem test_diagonal {sectionMap : Field (Vec 4)} (hp : 0 < param) (regular : Regular (sectionSlice sectionMap)) (test : chamberTests) :
    pair (sectionSlice sectionMap) param (testJet hp.le regular test) (testJet hp.le regular test) = areaHessian param sectionMap 0 test := by
  let points := sectionSlice sectionMap
  have smooth : ChamberSmooth (0 : Field ℝ) := contDiffOn_const
  have pos : StretchPositive param sectionMap (0 : Field ℝ) := by intro _ _ _; simp
  have factor := FoldedContactNormalizedHessian.contact_identity param points hp regular
  have int := FoldedContactJetIntegration.integrable hp.le regular smooth test (fun site inside => (pos site inside 0).ne')
  rw [area_eq factor 0 test pos, chamber_eq int]
  apply integral_congr_ae
  filter_upwards [CylinderTestJets.ae_mem_strip, (test_memLp hp.le regular test).coeFn_toLp] with site inside eqn
  let mass := weight points param site
  let fiber := dataAt points param site.1 site.2
  let ray := state points param (testField test) site
  have hw : 0 ≤ mass := weight_nonneg hp.le regular inside
  change hessian (params fiber) 0 ((test_memLp hp.le regular test).toLp _ site) ((test_memLp hp.le regular test).toLp _ site) = _
  rw [eqn]
  change hessian (params fiber) 0 (√mass • ray) (√mass • ray) = _
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hw, diagonal (center_regular (params fiber))]
  have tailEq : tail ray = slope points param (testField test) site := tail_pack ..
  have zeroSlope : slope points param (0 : Field ℝ) site = 0 := by ext index; fin_cases index <;> simp [FoldedContactJetIntegration.slope, normalizedSlope, derivAxis]
  rw [integrand, zeroSlope, tailEq, show tail (0 : Vec 3) = 0 by ext index; fin_cases index <;> rfl]
  rfl

end Cartan.FoldedGateJacobiCenterForm
