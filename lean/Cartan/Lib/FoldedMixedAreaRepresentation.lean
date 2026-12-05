import Cartan.Lib.FoldedMixedChamberJets
import Cartan.Lib.CompactParameterHessian

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.FoldedMixedAreaRepresentation

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral
open FoldedContactJetIntegration FoldedEnergyTesting FoldedGateJacobiTesting
open FoldedMixedFiberDifferential FoldedMixedChamberJets

def kernel (points : Field (Vec 3)) (param : ℝ) (height speed : Field ℝ) (test : chamberTests)
    (site : Site) := weight points param site * mixed (siteCoeff points param site, fieldJet points param height site)
      (fieldJet points param speed site) (fieldJet points param (testField test) site)

theorem representation {sectionMap : Field (Vec 4)} {param : ℝ} (hp : 0 < param)
    (regular : Regular (sectionSlice sectionMap))
    (box : ∀ time label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → (dataAt (sectionSlice sectionMap) param time label).WithinBudget)
    {height speed : Field ℝ} (hs : ChamberSmooth height) (ds : ChamberSmooth speed)
    (hg : ClosedJet param sectionMap height) (dg : ClosedJet param sectionMap speed) (test : chamberTests) :
    Integrable (kernel (sectionSlice sectionMap) param height speed test) CylinderTestJets.stripMeasure ∧
    areaPairing param sectionMap height speed test = ∫ site, kernel (sectionSlice sectionMap) param height speed test site ∂CylinderTestJets.stripMeasure := by
  let points := sectionSlice sectionMap
  let base := fieldJet points param height
  let vel := fieldJet points param speed
  let dir := fieldJet points param (testField test)
  let data := siteCoeff points param
  let state := fun arg : ℝ × Site => (data arg.2, base arg.2 + arg.1 • vel arg.2)
  let one := fun arg : ℝ × Site => weight points param arg.2 * first (state arg) (dir arg.2)
  let two := fun arg : ℝ × Site => weight points param arg.2 * mixed (state arg) (vel arg.2) (dir arg.2)
  let times := Icc (-1 : ℝ) 1
  let support := tsupport test.val
  have neighborhood : times ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have atZero : (0 : ℝ) ∈ times := mem_of_mem_nhds neighborhood
  have prepared := CylinderChamberDensity.test_properties test
  have ht : ChamberSmooth (testField test) := prepared.1.contDiffOn
  have positivityAt (amp : ℝ) (ha : amp ∈ times) (site : Site) (hi : site ∈ strip) (idx : Fin 4) :
      0 < Real.cos (base site + amp • vel site).1 - (data site).1 idx * Real.sin (base site + amp • vel site).1 := by
    have label : site.2 ∈ labels := ⟨by linarith [hi.2.1, Real.pi_pos],hi.2.2.le⟩
    have ampBound : |amp| ≤ 1 := abs_le.mpr ha
    have term := mul_le_mul ampBound (dg.1 site.1 site.2 label) (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))
    apply stretched (box _ _ hi.2) _ idx
    change |height site.1 site.2 + amp * speed site.1 site.2| ≤ _
    apply (abs_add_le ..).trans
    rw [abs_mul]
    linarith [hg.1 site.1 site.2 label]
  have continuousD (arg : ℝ × Site) (ha : arg.1 ∈ times) (hi : arg.2 ∈ strip) :
      ContinuousAt one arg ∧ ContinuousAt two arg := by
    have hc := (coeff_cont hp.le regular hi).comp (continuousAt_snd (p := arg))
    have hb := (field_cont hp.le regular hs hi).comp (continuousAt_snd (p := arg))
    have hv := (field_cont hp.le regular ds hi).comp (continuousAt_snd (p := arg))
    have hd := (field_cont hp.le regular ht hi).comp (continuousAt_snd (p := arg))
    have hw := (weight_cont hp.le regular hi).comp (continuousAt_snd (p := arg))
    have stateCont : ContinuousAt state arg := hc.prodMk (hb.add (continuousAt_fst.smul hv))
    have sm := FoldedMixedFiberDifferential.smooth (input := state arg) (positivityAt _ ha _ hi 0).ne'
    have grad := sm.fderiv_right (m := 1) (by norm_num)
    have hess := grad.fderiv_right (m := 0) (by norm_num)
    exact ⟨hw.mul ((grad.continuousAt.comp stateCont).clm_apply (continuousAt_const.prodMk hd)),
      hw.mul (((hess.continuousAt.comp stateCont).clm_apply (continuousAt_const.prodMk hv)).clm_apply (continuousAt_const.prodMk hd))⟩
  have vanish (amp : ℝ) (site : Site) (out : site ∉ support) : one (amp,site) = 0 ∧ two (amp,site) = 0 := by
    have zero : dir site = 0 := test_jet_zero points param test out
    have pairZero : ((0, (0 : Jet)) : Input) = 0 := rfl
    simp [one, two, first, mixed, zero, pairZero]
  have oneInt (amp : ℝ) (ha : amp ∈ times) : Integrable (fun site => one (amp,site)) CylinderTestJets.stripMeasure :=
    integrable_of_test test (fun site hi => (((continuousD (amp,site) ha hi).1.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)) (fun site out => (vanish amp site out).1)
  have twoInt : Integrable (fun site => two (0,site)) CylinderTestJets.stripMeasure :=
    integrable_of_test test (fun site hi => (((continuousD (0,site) atZero hi).2.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)) (fun site out => (vanish 0 site out).2)
  have kernelEq (site : Site) : two (0,site) = kernel points param height speed test site := by
    simp only [two, state, base, vel, dir, data, zero_smul, add_zero, kernel]
  refine ⟨twoInt.congr (Eventually.of_forall kernelEq), ?_⟩
  letI : IsFiniteMeasureOnCompacts CylinderTestJets.stripMeasure := by
    rw [CylinderTestJets.stripMeasure_eq]; infer_instance
  have integralRule := Variation.hasDerivAt_setIntegral_compact (measure := CylinderTestJets.stripMeasure)
    (density := one) (density' := two) (support := support) isCompact_Icc prepared.2.1 neighborhood
    (fun arg ha => (continuousD arg ha.1 (prepared.2.2 ha.2)).1.continuousWithinAt)
    (fun arg ha => (continuousD arg ha.1 (prepared.2.2 ha.2)).2.continuousWithinAt)
    (fun amp ha site hi => (first_along (data := data site) (base := base site) (speed := vel site) (dir site)
      (amp := amp) (positivityAt amp ha site (prepared.2.2 hi) 0).ne').const_mul (weight points param site))
  have factor := FoldedContactNormalizedHessian.contact_identity param points hp regular
  have rep (amp : ℝ) (ha : amp ∈ times) : firstVariation param sectionMap (height + amp • speed) test =
      ∫ site in support, one (amp,site) ∂CylinderTestJets.stripMeasure := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun site out => (vanish amp site out).1), ← chamber_eq (oneInt amp ha)]
    unfold firstVariation chamber
    apply integral_congr_ae
    filter_upwards [] with time
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro label hl
    let site : Site := (time,label)
    have hi : site ∈ strip := ⟨mem_univ _, hl⟩
    have rule := first_at factor (height + amp • speed) test hi (positivityAt amp ha site hi)
    exact rule.trans (by simp only [one, state, data, base, dir, vel, affine_jet points param hs ds amp hi]; rfl)
  have germ : (fun amp => firstVariation param sectionMap (height + amp • speed) test) =ᶠ[𝓝 0]
      fun amp => ∫ site in support, one (amp,site) ∂CylinderTestJets.stripMeasure := eventually_of_mem neighborhood rep
  change deriv _ 0 = _
  rw [germ.deriv_eq, integralRule.deriv, setIntegral_eq_integral_of_forall_compl_eq_zero (fun site out => (vanish 0 site out).2)]
  exact integral_congr_ae (Eventually.of_forall kernelEq)

end Cartan.FoldedMixedAreaRepresentation
