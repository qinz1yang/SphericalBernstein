import Cartan.Lib.FoldedCenterFirstVariationFiber
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.FoldedPrescribedVolumePairing

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Cartan.FoldedCenterLoadComparison

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactTestIntegral FoldedContactJetIntegration
open FoldedCenterFirstVariationFiber FoldedContactShiftEnergy FoldedEnergyTesting

private abbrev Input := ℝ × Coeff × Jet
private def evaluate (arg : Input) := arg.1 * linear arg.2.1 arg.2.2

private theorem normalized_threshold {error : ℝ} (positive : 0 < error) : ∃ tolerance : ℝ, 0 < tolerance ∧ tolerance ≤ 1 ∧
    ∀ {before after : Coeff} {ratio : ℝ} {first last : Jet}, ‖before‖ ≤ 5 → dist after before ≤ tolerance →
      |ratio - 1| ≤ tolerance → ‖last-first‖ ≤ tolerance * ‖first‖ →
      |ratio * linear after last - linear before first| ≤ error * ‖first‖ := by
  have reg : Continuous evaluate := continuous_fst.mul ((linear_continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
    (continuous_snd.comp continuous_snd))
  have uc := (isCompact_closedBall (0 : Input) 6).uniformContinuousOn_of_continuous reg.continuousOn
  obtain ⟨delta,deltaPos,uniform⟩ := Metric.uniformContinuousOn_iff_le.mp uc error positive
  let tol := min delta 1
  have tolPos : 0 < tol := lt_min deltaPos zero_lt_one
  refine ⟨tol,tolPos,min_le_right ..,?_⟩
  intro before after ratio first last bounded close ratioBound change
  by_cases zero : first = 0
  · subst first
    simp only [sub_zero,norm_zero,mul_zero,norm_le_zero_iff] at change
    simp [change]
  have normPos := norm_pos_iff.mpr zero
  let inv := ‖first‖⁻¹
  have invPos : 0 < inv := inv_pos.mpr normPos
  have cancel : inv * ‖first‖ = 1 := inv_mul_cancel₀ normPos.ne'
  let origin : Input := (1,before,inv • first)
  let nearby : Input := (ratio,after,inv • last)
  have one : ‖inv • first‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos invPos,cancel]
  have size : ‖origin‖ ≤ 5 := by
    change max ‖(1:ℝ)‖ (max ‖before‖ ‖inv • first‖) ≤ 5
    rw [one]; exact max_le (by norm_num) (max_le bounded (by norm_num))
  have step : dist nearby origin ≤ tol := by
    change max (dist ratio 1) (max (dist after before) (dist (inv • last) (inv • first))) ≤ tol
    refine max_le ratioBound (max_le close ?_)
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos invPos]
    calc
      inv * ‖last-first‖ ≤ inv * (tol * ‖first‖) := mul_le_mul_of_nonneg_left change invPos.le
      _ = tol := by rw [mul_left_comm,cancel,mul_one]
  have mem : origin ∈ closedBall (0 : Input) 6 := by rw [mem_closedBall,dist_zero_right]; linarith
  have mem' : nearby ∈ closedBall (0 : Input) 6 := by
    rw [mem_closedBall]
    exact (dist_triangle nearby origin 0).trans ((add_le_add (step.trans (min_le_right ..))
      (show dist origin 0 ≤ 5 by simpa using size)).trans (by norm_num))
  have comparison := uniform nearby mem' origin mem (step.trans (min_le_left ..))
  change |ratio * linear after (inv • last) - 1 * linear before (inv • first)| ≤ error at comparison
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,one_mul,mul_left_comm,← mul_sub,abs_mul,abs_of_pos invPos] at comparison
  have result := mul_le_mul_of_nonneg_right comparison normPos.le
  calc
    _ = (inv * |ratio * linear after last - linear before first|) * ‖first‖ := by rw [mul_comm inv,mul_assoc,cancel,mul_one]
    _ ≤ _ := result

private theorem weight_finite {moving : MovingData} {param : ℝ} (positive : 0 < param) (small : param ≤ 1)
    (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param) (reg : Regular (angularSlice moving param)) :
    Integrable (weight (angularSlice moving param) param) CylinderTestJets.stripMeasure := by
  let ref := angularSlice moving param
  have major := (FoldedBracketingRadial.mass_integrable positive small).mul_prod (integrableOn_const (μ := (volume : Measure ℝ))
    (s := Ioo (0:ℝ) (Real.pi/6)) measure_Ioo_lt_top.ne (C := (2000:ℝ)))
  apply major.mono'
  · change AEStronglyMeasurable _ CylinderTestJets.stripMeasure
    rw [CylinderTestJets.stripMeasure_eq]
    apply ContinuousOn.aestronglyMeasurable _ (MeasurableSet.univ.prod measurableSet_Ioo)
    intro site inside
    have sl := continuous_slice positive.le reg inside
    have mass := (CylinderTailWeight.mass_continuous positive.le).continuousAt.comp (continuousAt_fst (p := site))
    exact (((mass.mul (by fun_prop)).mul (sl.jac.mul (continuousAt_const.add (sl.speed.pow 2)).sqrt))).continuousWithinAt
  · filter_upwards [CylinderTestJets.ae_mem_strip] with site inside
    let sl := measureSlice ref param site.1 site.2
    obtain ⟨pointUnit,len,gaps⟩ := reg.2 site.1 site.2 inside.2
    have gapsBound : (∏ index, sliceGap (ref site.1 site.2) index) ≤ 27 := calc
      _ ≤ ∏ _index : Fin 3, (3:ℝ) := Finset.prod_le_prod₀ (fun index _ => (gaps index).le) (fun index _ => by
        simpa only [ref,pointUnit,mul_one] using (le_abs_self _).trans (FoldedOrbitGapForms.gap_abs_le (ref site.1 site.2) index))
      _ = 27 := by norm_num
    have hlen : sl.length ≤ 8 := (tube.regular _ _ 0 inside.2 (by norm_num)).2.2
    have hspeed : √(1+sl.speed^2) ≤ 2 := (cylinder.slice _ _ inside.2).2.1.le.trans (by norm_num)
    have labelInside : site.2 ∈ Ioo (0:ℝ) (Real.pi/6) := inside.2
    have cpos := Real.cos_pos_of_mem_Ioo (x := 3*site.2) ⟨by linarith [labelInside.1,Real.pi_pos],by linarith [labelInside.2]⟩
    rw [Real.norm_of_nonneg (weight_nonneg positive.le reg inside)]
    change _ ≤ MovingWindowForms.radialMass param site.1 * 2000
    apply (show weight ref param site = MovingWindowForms.radialMass param site.1 *
        (3 * sl.length * (∏ index, sliceGap (ref site.1 site.2) index) * √(1+sl.speed^2)) by
      unfold weight massRatio sl measureSlice; field_simp [cpos.ne']).le.trans
    apply mul_le_mul_of_nonneg_left _ (CylinderTailWeight.mass_nonneg positive.le _)
    calc
      _ ≤ 3 * 8 * 27 * (2 : ℝ) := by gcongr; exact Finset.prod_nonneg fun index _ => (gaps index).le
      _ ≤ 2000 := by norm_num

private theorem norm_data {data : MovingData} {param : ℝ} (bounds : CylinderBounds data param) {site : ℝ × ℝ}
    (inside : site ∈ strip) : ‖coefficients (dataAt (angularSlice data param) param site.1 site.2)‖ ≤ 5 := by
  let fiber := dataAt (angularSlice data param) param site.1 site.2
  obtain ⟨shape, speed, gradient, _⟩ := bounds.slice site.1 site.2 inside.2
  change (∑ index, fiber.curv index ^ 2) < 25 at shape
  change Real.sqrt (1 + fiber.speed ^ 2) < 13 / 10 at speed
  change |fiber.gradient| < 2 at gradient
  change ‖coefficients fiber‖ ≤ 5
  simp only [coefficients,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun index => ?_,?_,gradient.le.trans (by norm_num)⟩
  · have h := Finset.single_le_sum (f := fun idx : Fin 4 => fiber.curv idx ^ 2) (fun idx _ => sq_nonneg _) (Finset.mem_univ index)
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 1+fiber.speed^2),Real.sqrt_nonneg (1+fiber.speed^2),
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (1+fiber.speed^2)] : -(13/10:ℝ) < √(1+fiber.speed^2)) speed]

theorem pointwise_transfer {moving : MovingData} {param error : ℝ} (hp : 0 ≤ param) (cylinder : CylinderBounds moving param)
    (he : 0 < error) (small : error ≤ 1) : ∃ tol : ℝ, 0 < tol ∧ ∀ {actual : Field (Vec 3)},
      let ref := angularSlice moving param
      Regular ref → CoefficientsClose param ref actual tol → ∀ test site, site ∈ strip →
        |loadJet actual param test site - loadJet ref param test site| ≤ error * (√(weight ref param site) * √(energyJet ref param test site)) ∧
        (1-error)^4 * energyJet ref param test site ≤ energyJet actual param test site := by
  obtain ⟨delta,deltaPos,_,approx⟩ := normalized_threshold he
  let tol := min delta error
  have positive : 0 < tol := lt_min deltaPos he
  refine ⟨tol,positive,?_⟩
  intro actual ref regular close test site inside
  let old := measureSlice ref param site.1 site.2
  let fresh := measureSlice actual param site.1 site.2
  let oldCoeff := coefficients (dataAt ref param site.1 site.2)
  let newCoeff := coefficients (dataAt actual param site.1 site.2)
  let oldSlope := slope ref param (testField test) site
  let newSlope := slope actual param (testField test) site
  let value := test.val site
  let first : Jet := (value,oldSlope)
  let last : Jet := (value,newSlope)
  let ratio := massRatio fresh / massRatio old
  obtain ⟨cc,cs,cg,cm,cd⟩ := close site.1 site.2 inside.2
  obtain ⟨_,len,gaps⟩ := regular.2 site.1 site.2 inside.2
  have cp := Real.cos_pos_of_mem_Ioo (x := 3*site.2) ⟨by linarith [inside.2.1,Real.pi_pos],by linarith [inside.2.2]⟩
  have mpos : 0 < massRatio old := mul_pos (div_pos (mul_pos len (Finset.prod_pos fun index _ => gaps index)) cp) (Real.sqrt_pos.mpr (by positivity))
  have mr : |ratio-1| ≤ tol := by
    rw [show ratio - 1 = (massRatio fresh - massRatio old) / massRatio old by dsimp [ratio]; field_simp,abs_div,abs_of_pos mpos]
    exact (div_le_iff₀ mpos).mpr cm
  have cslope : ‖newSlope-oldSlope‖ ≤ tol * ‖oldSlope‖ := cd _ _
  have norms : ‖oldSlope‖ ≤ ‖first‖ := le_max_right ..
  have dc : dist newCoeff oldCoeff ≤ tol := by
    simp only [newCoeff,oldCoeff,coefficients,Prod.dist_eq,max_le_iff]
    exact ⟨(dist_pi_le_iff positive.le).mpr cc,cs,cg⟩
  have dj : ‖last-first‖ ≤ tol * ‖first‖ := by
    change max ‖value-value‖ ‖newSlope-oldSlope‖ ≤ _
    simpa only [sub_self,norm_zero,max_eq_right (norm_nonneg _)] using cslope.trans (mul_le_mul_of_nonneg_left norms positive.le)
  have compare := @approx oldCoeff newCoeff ratio first last (norm_data cylinder inside) (dc.trans (min_le_left ..))
    (mr.trans (min_le_left ..)) (dj.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _)))
  have same : weight actual param site = weight ref param site * ratio := by
    change _ * massRatio fresh = (_ * massRatio old) * (massRatio fresh / massRatio old)
    field_simp [mpos.ne']
  have weightPos := weight_nonneg hp regular inside
  have squared : ‖first‖ ≤ √(value^2+‖oldSlope‖^2) := by
    change max |value| ‖oldSlope‖ ≤ _
    apply max_le
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · nth_rw 1 [← Real.sqrt_sq (norm_nonneg oldSlope)]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  constructor
  · change |weight actual param site * linear newCoeff last - weight ref param site * linear oldCoeff first| ≤ _
    rw [same,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg weightPos,energy_jet_norm,Real.sqrt_mul weightPos,
      ← mul_assoc (√(weight ref param site)),Real.mul_self_sqrt weightPos,mul_left_comm error]
    exact mul_le_mul_of_nonneg_left (compare.trans (mul_le_mul_of_nonneg_left squared he.le)) weightPos
  · have scalar : 1-error ≤ ratio := by linarith only [(abs_le.mp mr).1,min_le_right delta error]
    have triangle := norm_sub_norm_le oldSlope newSlope
    rw [norm_sub_rev] at triangle
    have tail : (1-error)*‖oldSlope‖ ≤ ‖newSlope‖ := by nlinarith only [triangle,cslope,mul_le_mul_of_nonneg_right (min_le_right delta error) (norm_nonneg oldSlope)]
    have good := sub_nonneg.mpr small
    have squareSlope := (sq_le_sq₀ (mul_nonneg good (norm_nonneg _)) (norm_nonneg _)).2 tail
    have factorSq : (1-error)^2 ≤ 1 := by nlinarith only [mul_nonneg he.le good,he.le]
    have oneLower : (1-error)^2 ≤ ratio := by nlinarith only [scalar,mul_nonneg he.le good]
    have jetLower : (1-error)^2 * (value^2+‖oldSlope‖^2) ≤ value^2+‖newSlope‖^2 := by
      nlinarith only [squareSlope,mul_le_mul_of_nonneg_right factorSq (sq_nonneg value)]
    rw [energy_jet_norm,energy_jet_norm,same]
    change (1-error)^4 * (weight ref param site * (value^2+‖oldSlope‖^2)) ≤ weight ref param site * ratio * (value^2+‖newSlope‖^2)
    have mul := mul_le_mul oneLower jetLower (mul_nonneg (sq_nonneg _) (by positivity)) (le_trans good scalar)
    linear_combination weight ref param site * mul

def FittedBudget (moving : MovingData) (param : ℝ) : Prop :=
  let fitted := roundSection moving (fittedRows moving param)
  ∃ bound : ℝ, 0 ≤ bound ∧ bound < 1/2^52 ∧ ∀ test : chamberTests,
    |firstVariation param fitted 0 test| ≤ bound * energyNorm param fitted (testField test)

theorem transfer_fitted {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (cylinder : CylinderBounds moving (parameter dim))
    (budget : FittedBudget moving (parameter dim)) :
    FineCenters moving dim (fun rows _ => let actual := roundSection moving rows
      ∀ test, UnitTest (parameter dim) actual test → |firstVariation (parameter dim) actual 0 test| ≤ 1/2^52) := by
  let param := parameter dim
  let fitted := roundSection moving (fittedRows moving param)
  let ref := angularSlice moving param
  let measure := CylinderTestJets.stripMeasure
  let mass := √(∫ site, weight ref param site ∂measure)
  let target : ℝ := 1/2^52
  obtain ⟨bound,boundNonneg,margin,testBound⟩ := budget
  have ht : 0 < target := by norm_num [target]
  have hm : 0 ≤ mass := Real.sqrt_nonneg _
  have hp := FoldedBracketingCoefficients.parameters dimension
  have gap : 0 < target-bound := sub_pos.mpr margin
  let denom := mass + 2*target + 1
  have denPos : 0 < denom := by dsimp only [denom]; linarith
  let error := min (1/2 : ℝ) ((target-bound)/denom)
  have he : 0 < error := lt_min (by norm_num) (div_pos gap denPos)
  have small : error ≤ 1 := (min_le_left ..).trans (by norm_num : (1/2 : ℝ) ≤ 1)
  have loss : bound + error * mass ≤ target * (1-error)^2 := by
    have h : error * denom ≤ target-bound := (le_div_iff₀ denPos).mp (min_le_right ..)
    dsimp only [denom] at h
    nlinarith only [h,he.le,mul_nonneg ht.le (sq_nonneg error)]
  obtain ⟨tol,positive,transfer⟩ := pointwise_transfer hp.1.le cylinder he small
  obtain ⟨cutoff,cutPos,coeff⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder tol positive
  refine ⟨cutoff,cutPos,?_⟩
  intro rows force prepared actual test unit
  let now := sectionSlice actual
  obtain ⟨before,after,close,_⟩ := coeff rows force prepared
  have fittedEq : sectionSlice fitted = ref := FoldedFittedCenterHessian.fitted_slice ..
  have main (sectionMap : Field (Vec 4)) (reg : Regular (sectionSlice sectionMap)) :
      firstVariation param sectionMap 0 test = ∫ site, loadJet (sectionSlice sectionMap) param test site ∂measure :=
    (first_eq sectionMap hp.1 reg test).trans (chamber_eq (load_integrable hp.1.le reg test))
  have energy (sectionMap : Field (Vec 4)) (reg : Regular (sectionSlice sectionMap)) :
      energySq param sectionMap (testField test) = ∫ site, energyJet (sectionSlice sectionMap) param test site ∂measure :=
    (energy_sq_eq sectionMap param test).trans (chamber_eq (energy_integrable hp.1.le reg test))
  have regFit : Regular (sectionSlice fitted) := fittedEq.symm ▸ before
  have ef := energy fitted regFit
  have ff := main fitted regFit
  rw [fittedEq] at ff ef
  have ea := energy actual after
  have fa := main actual after
  have intOld := energy_integrable hp.1.le before test
  have intNew := energy_integrable hp.1.le after test
  have posMass : ∀ᵐ site ∂measure, 0 ≤ weight ref param site := CylinderTestJets.ae_mem_strip.mono fun _ hs => weight_nonneg hp.1.le before hs
  have posEnergy (points : Field (Vec 3)) (reg : Regular points) : ∀ᵐ site ∂measure, 0 ≤ energyJet points param test site :=
    CylinderTestJets.ae_mem_strip.mono fun site hs => by
      rw [energy_jet_norm]; exact mul_nonneg (weight_nonneg hp.1.le reg hs) (by positivity)
  have both (site) (hs : site ∈ strip) := transfer before close test site hs
  have diff := FoldedPrescribedVolumePairing.integral_le_energy_product (measure := measure) he.le
    (weight_finite hp.1 hp.2 tube cylinder before) intOld posMass (posEnergy ref before)
    (CylinderTestJets.ae_mem_strip.mono fun site hs => (both site hs).1)
  have actualBound : |firstVariation param actual 0 test - firstVariation param fitted 0 test| ≤
      error * (mass * energyNorm param fitted (testField test)) := by
    rw [fa,ff,← integral_sub (load_integrable hp.1.le after test) (load_integrable hp.1.le before test)]
    unfold energyNorm
    rw [ef]
    exact diff
  have compareEnergy := integral_mono_ae (μ := measure) (intOld.const_mul ((1-error)^4)) intNew
    (CylinderTestJets.ae_mem_strip.mono fun site hs => (both site hs).2)
  rw [integral_const_mul,← ef,← ea] at compareEnergy
  let size := energyNorm param fitted (testField test)
  have sizeNonneg : 0 ≤ size := Real.sqrt_nonneg _
  have sizeSq : size^2 = energySq param fitted (testField test) := Real.sq_sqrt (ef ▸ integral_nonneg_of_ae (posEnergy ref before))
  have newBound := (Real.sqrt_le_iff.mp unit).2
  have cap : (1-error)^2 * size ≤ 1 := by
    apply (sq_le_sq₀ (mul_nonneg (sq_nonneg _) sizeNonneg) zero_le_one).mp
    rw [mul_pow,sizeSq,← pow_mul]
    exact compareEnergy.trans newBound
  calc
    _ ≤ |firstVariation param actual 0 test - firstVariation param fitted 0 test| + |firstVariation param fitted 0 test| := by
      simpa only [sub_add_cancel] using abs_add_le (firstVariation param actual 0 test - firstVariation param fitted 0 test) (firstVariation param fitted 0 test)
    _ ≤ error * (mass * size) + bound * size := add_le_add actualBound (testBound test)
    _ = (bound + error * mass) * size := by ring
    _ ≤ (target * (1-error)^2) * size := mul_le_mul_of_nonneg_right loss sizeNonneg
    _ ≤ target := by rw [mul_assoc]; exact mul_le_of_le_one_right ht.le cap

end Cartan.FoldedCenterLoadComparison
