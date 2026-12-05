import Cartan.Lib.FoldedMixedTestForms

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Cartan.FoldedMixedTestContinuity

open Folded SharpContinuation FoldedEnergyTesting FoldedEnergyJetSpace FoldedContactWeakVariation FoldedPrescribedVolumePairing
open FoldedAreaJetVariations FoldedMixedTestForms FoldedGatedEnergyIntegrability FoldedEnergyTestRealization

private theorem decode_smul (param : ℝ) (sectionMap : Field (Vec 4)) (site : Site) (scalar : ℝ) (val : Vec 3) :
    decode param sectionMap site (scalar • val) = scalar • decode param sectionMap site val := by
  ext <;> simp [decode] <;> ring

private theorem uniform_on_support {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap)
    {base : Field ℝ} (reg : RegularBase param sectionMap base) (test : chamberTests) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ site ∈ tsupport test.val, ∀ direction : Jet,
      |3 * curvature (uncurry (density (sectionSlice sectionMap) param)) (site,jetAt base site) direction (jetAt (testField test) site)| ≤
        bound * ‖encode param sectionMap site direction‖ := by
  let lag := uncurry (density (sectionSlice sectionMap) param)
  let kernel := fun arg : Site × Vec 3 => 3 * curvature lag (arg.1,jetAt base arg.1) (decode param sectionMap arg.1 arg.2) (jetAt (testField test) arg.1)
  let support := tsupport test.val
  have compact := (CylinderChamberDensity.test_properties test).2.1
  have subset := (CylinderChamberDensity.test_properties test).2.2
  have area : IsCompact (support ×ˢ Metric.sphere (0 : Vec 3) 1) := compact.prod (isCompact_sphere ..)
  have continuous : ContinuousOn kernel (support ×ˢ Metric.sphere (0 : Vec 3) 1) := by
    intro arg member
    have inside := subset member.1
    have pos : ContinuousAt (fun arg : Site × Vec 3 => (arg.1,jetAt base arg.1)) arg :=
      continuousAt_fst.prodMk ((jet_regular reg.smooth inside).continuousAt.comp continuousAt_fst)
    have raw := ((reg.joint arg.1 inside).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have direction : ContinuousAt (fun arg : Site × Vec 3 => ((0 : Site),decode param sectionMap arg.1 arg.2)) arg :=
      continuousAt_const.prodMk (decode_joint frame inside arg.2)
    have probe : ContinuousAt (fun arg : Site × Vec 3 => ((0 : Site),jetAt (testField test) arg.1)) arg :=
      continuousAt_const.prodMk ((jet_regular (test_smooth test) inside).continuousAt.comp continuousAt_fst)
    have curvCont := ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ lag)) (f := fun arg : Site × Vec 3 => (arg.1,jetAt base arg.1)) raw.continuousAt pos
    exact (continuousAt_const.mul ((curvCont.clm_apply direction).clm_apply probe)).continuousWithinAt
  obtain ⟨bound, cap⟩ := area.exists_bound_of_continuousOn continuous
  refine ⟨|bound|, abs_nonneg _, ?_⟩
  intro site member direction
  let vector := encode param sectionMap site direction
  have inverse : decode param sectionMap site vector = direction := decode_encode frame (subset member) direction
  by_cases vanish : vector = 0
  · have zero : direction = 0 := by rw [← inverse, vanish]; simp [decode]
    rw [zero, show encode param sectionMap site 0 = 0 from encode_zero ..]
    simp [curvature, show ((0,0) : Joint) = 0 from rfl]
  let normalized := ‖vector‖⁻¹ • vector
  have unit : ‖normalized‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) vanish
  have normalizedMem : normalized ∈ Metric.sphere (0 : Vec 3) 1 := by simpa [Metric.mem_sphere] using unit
  have estimate := (cap (site,normalized) ⟨member,normalizedMem⟩).trans (le_abs_self bound)
  change |kernel (site,normalized)| ≤ |bound| at estimate
  have scale : ‖vector‖ • normalized = vector := by simp [normalized, smul_smul, (norm_ne_zero_iff.mpr vanish)]
  have equal : 3 * curvature lag (site,jetAt base site) direction (jetAt (testField test) site) = ‖vector‖ * kernel (site,normalized) := by
    rw [← inverse, ← scale, decode_smul, curvature_smul_left, scale]
    dsimp only [kernel]; ring
  rw [equal, abs_mul, abs_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right estimate (norm_nonneg _)

theorem mixed_dual_bound {param : ℝ} {sectionMap : Field (Vec 4)} (frame : Frame param sectionMap)
    {base : Field ℝ} (reg : RegularBase param sectionMap base) (test : chamberTests) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ field : Field ℝ, ∀ member : MemLp (encoded param sectionMap field) 2 stripMeasure,
      |mixed param sectionMap base field (testField test)| ≤ bound * ‖member.toLp _‖ := by
  let support := tsupport test.val
  let weight := support.indicator (fun _ => (1 : ℝ))
  have compact := (CylinderChamberDensity.test_properties test).2.1
  have weightFinite : Integrable weight stripMeasure := by
    rw [stripMeasure_eq]
    apply Integrable.integrableOn
    exact (integrable_indicator_iff compact.measurableSet).mpr (integrableOn_const (compact.measure_lt_top (μ := (volume : Measure Site))).ne)
  have weightPos : ∀ᵐ site ∂stripMeasure, 0 ≤ weight site := Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨size, sizePos, bound⟩ := uniform_on_support frame reg test
  refine ⟨size * √(∫ site, weight site ∂stripMeasure), by positivity, ?_⟩
  intro field member
  let squared := fun site : Site => ‖encoded param sectionMap field site‖ ^ 2
  have sqFinite : Integrable squared stripMeasure := (memLp_two_iff_integrable_sq_norm member.aestronglyMeasurable).mp member
  let mixedField := mixedDensity (uncurry (density (sectionSlice sectionMap) param)) base field (testField test)
  have point : ∀ᵐ site ∂stripMeasure, |mixedField site| ≤ size * (√(squared site) * √(weight site)) := by
    filter_upwards with site
    by_cases inside : site ∈ support
    · simp only [weight, indicator_of_mem inside, squared, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one, mul_one]
      exact bound site inside (jetAt field site)
    · simp only [mixedField, mixed_zero_right _ _ _ inside, abs_zero, weight, indicator_of_notMem inside, Real.sqrt_zero, mul_zero, le_refl]
  have estimate := integral_le_energy_product sizePos sqFinite weightFinite (Eventually.of_forall fun _ => sq_nonneg _) weightPos point
  have eqNorm : √(∫ site, squared site ∂stripMeasure) = ‖member.toLp _‖ := by
    have same : squared =ᵐ[stripMeasure] energyDensity param sectionMap field := ae_interior.mono fun _ h => norm_sq_encoded frame field ⟨mem_univ _,h⟩
    rw [← energyNorm_eq_norm frame member, energyNorm, energySq_eq_integral (sqFinite.congr same), integral_congr_ae same]
  exact estimate.trans_eq (by rw [eqNorm]; ring)

theorem mixed_tendsto {moving : MovingData} {param : ℝ} {rows : BandRows} (chart : Prepared moving param rows)
    {base : Field ℝ} (reg : RegularBase param (roundSection moving rows) base) (test : chamberTests) {height : Field ℝ}
    (smooth : ChamberSmooth height) (member : MemLp (encoded param (roundSection moving rows) height) 2 stripMeasure)
    {seq : ℕ → chamberTests} (limit : Tendsto (fun index => testMap chart (seq index)) atTop (𝓝 (member.toLp _))) :
    Tendsto (fun index => mixed param (roundSection moving rows) base (testField (seq index)) (testField test)) atTop
      (𝓝 (mixed param (roundSection moving rows) base height (testField test))) := by
  obtain ⟨bound, _, pair⟩ := mixed_dual_bound chart.frame reg test
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [mul_zero] using (tendsto_const_nhds (x := bound)).mul (tendsto_iff_dist_tendsto_zero.mp limit))
  intro index
  let field := testField (seq index)
  have equal := encoded_sub_ae param (roundSection moving rows) (test_smooth (seq index)) smooth
  have errorMem := (memLp_congr_ae equal).mpr ((chart.testMem (seq index)).sub member)
  have normEq := congrArg norm ((errorMem.toLp_congr ((chart.testMem (seq index)).sub member) equal).trans ((chart.testMem (seq index)).toLp_sub member))
  rw [Real.dist_eq, ← mixed_sub_left reg (test_smooth (seq index)) smooth test, dist_eq_norm]
  exact (pair _ errorMem).trans_eq (congrArg (fun val => bound * val) normEq)

end Cartan.FoldedMixedTestContinuity
