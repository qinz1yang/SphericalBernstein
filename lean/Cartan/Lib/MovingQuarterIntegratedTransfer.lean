import Cartan.Lib.CompactEllipseEnergy
import Cartan.Lib.QuarterEnergyWeights
import Cartan.Lib.MovingSplineSpans
import Cartan.Lib.SpatialHolomorphicJets

noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology ENNReal ContDiff

namespace Cartan.MovingQuarterIntegratedTransfer

open MovingSplineSpans QuarterLobattoTransfer QuarterEnergyWeights SpatialHolomorphicJets

theorem integral_on_spans (field : Field ℝ)
    (meas : AEMeasurable (fun pos : ℝ × ℝ => ENNReal.ofReal (field pos.1 pos.2)) (volume.restrict chamber)) :
    (∫⁻ pos in chamber, ENNReal.ofReal (field pos.1 pos.2)) = positiveIntegral 1 1 field := by
  have same : (Ioo (0 : ℝ) 1 \ badRadials) =ᵐ[volume] Ioo 0 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (finite_bad.countable.measure_zero (μ := volume))] with pos hp
    simp [show pos ∉ badRadials from hp]
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, chamber, setLIntegral_prod _ meas, Measure.restrict_congr_set same]
  rfl

theorem compact_exhaustion (field : ℝ × ℝ → ℝ≥0∞) (bound : ℝ≥0∞)
    (local_bound : ∀ patch ⊆ chamber, IsCompact patch → ∫⁻ pos in patch, field pos ≤ bound) :
    ∫⁻ pos in chamber, field pos ≤ bound := by
  letI : LocallyCompactSpace chamber := chamber_open.locallyCompactSpace
  let pieces (num : ℕ) := (Subtype.val : chamber → ℝ × ℝ) '' compactCovering chamber num
  have union : (⋃ num, pieces num) = chamber := by simp [pieces, ← image_iUnion, iUnion_compactCovering]
  have mono : Monotone pieces := fun _ _ order => image_mono (compactCovering_subset chamber order)
  rw [← union, setLIntegral_iUnion_of_directed _ mono.directed_le]
  exact iSup_le fun num => local_bound _ (fun _ ⟨pre, _, eqn⟩ => eqn ▸ pre.property)
    ((isCompact_compactCovering chamber num).image continuous_subtype_val)

theorem energy_of_regular (data : MovingData) (nodes : quarterNodes data)
    (envelope : integralEnvelope data) {target : ℝ} (ht : target ∈ Icc (0 : ℝ) (1/4))
    (regular : Regular chamber (fun point => (cofactorFields data point.1 point.2.1 point.2.2).numerator))
    (multiplier_cont : ContinuousOn (fun pos : ℝ × ℝ => (cofactorFields data target pos.1 pos.2).multiplier) chamber) :
    forcingEnergy data target < ENNReal.ofReal (((1 : ℝ) / 2 ^ 52) ^ 2) := by
  let numer (point : ℂ × ℝ × ℝ) := (cofactorFields data (quarterParam point.1) point.2.1 point.2.2).numerator
  have reg : Regular chamber numer := by
    constructor
    · intro point hp
      have smooth := regular.smooth (quarterParam point.1, point.2) hp
      simpa only [numer, Function.comp_def] using smooth.comp point (by unfold quarterParam; fun_prop : ContDiffAt ℝ ∞
        (fun arg : ℂ × ℝ × ℝ => (quarterParam arg.1, arg.2)) point)
    · intro pos hp
      exact (regular.holomorphic pos hp).comp (by unfold quarterParam; fun_prop : Differentiable ℂ quarterParam)
  let weight (pos : ℝ × ℝ) : ℝ := √(etaDensity pos.1 pos.2) * (cofactorFields data target pos.1 pos.2).multiplier
  let family (param : ℂ) (pos : ℝ × ℝ) := (weight pos : ℂ) * numer (param, pos)
  let slope (param : ℂ) (pos : ℝ × ℝ) := (weight pos : ℂ) * fderiv ℝ numer (param, pos) (1, 0)
  have hc : ContinuousOn (fun pos => (weight pos : ℂ)) chamber := by
    apply continuous_ofReal.comp_continuousOn
    apply ContinuousOn.mul _ multiplier_cont
    unfold etaDensity
    fun_prop
  have cont (param : ℂ) : ContinuousOn (family param) chamber := by
    apply hc.mul
    intro pos hp
    exact ((reg.smooth (param,pos) hp).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have joint : ContinuousOn (Function.uncurry slope) (univ ×ˢ chamber) := by
    apply (hc.comp continuous_snd.continuousOn (fun _ hm => hm.2)).mul
    intro point hp
    exact ((reg.directional chamber_open (1,0)).smooth point hp.2).continuousAt.continuousWithinAt
  have deriv_formula (pos : ℝ × ℝ) (hp : pos ∈ chamber) (param : ℂ) :
      HasDerivAt (fun arg => family arg pos) (slope param pos) param := by
    have analytic := reg.holomorphic pos hp param
    have cr := differentiableAt_complex_iff_differentiableAt_real.mp analytic
    have deriv_eq := complexOfReal_deriv cr.1 cr.2
    have full := slice_derivative ((reg.smooth (param,pos) hp).differentiableAt (by simp)) 1
    exact ((deriv_eq.trans full) ▸ analytic.hasDerivAt).const_mul (weight pos : ℂ)
  have in_square {pos : ℝ × ℝ} (hp : pos ∈ chamber) : unitSquare pos.1 pos.2 := ⟨hp.1.1, hp.2⟩
  have eq_real (sample : ℝ) (param : ℂ) (eqn : quarterParam param = sample) (pos : ℝ × ℝ) (hp : pos ∈ chamber) :
      (family param pos).re ^ 2 = etaDensity pos.1 pos.2 * ((cofactorFields data target pos.1 pos.2).multiplier *
        (cofactorFields data sample pos.1 pos.2).numerator.re) ^ 2 := by
    simp only [family, Complex.re_ofReal_mul, numer, eqn, weight, mul_pow, Real.sq_sqrt (eta_nonneg (in_square hp))]
    ring
  have eq_norm (param : ℂ) (pos : ℝ × ℝ) (hp : pos ∈ chamber) :
      ‖family param pos‖ ^ 2 = etaDensity pos.1 pos.2 * ((cofactorFields data target pos.1 pos.2).multiplier *
        ‖(cofactorFields data (quarterParam param) pos.1 pos.2).numerator‖) ^ 2 := by
    simp only [family, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, weight,
      Real.sq_sqrt (eta_nonneg (in_square hp)), numer]
    ring
  have to_integral (field : Field ℝ) (bounded : ℝ × ℝ → ℝ) (cont_bound : ContinuousOn bounded chamber)
      (eqn : ∀ pos ∈ chamber, bounded pos = field pos.1 pos.2) :
      (∫⁻ pos in chamber, ENNReal.ofReal (bounded pos)) = positiveIntegral 1 1 field := by
    have same : bounded =ᵐ[volume.restrict chamber] fun pos => field pos.1 pos.2 :=
      (ae_restrict_mem chamber_open.measurableSet).mono eqn
    have eqn' := same.fun_comp ENNReal.ofReal
    exact (lintegral_congr_ae eqn').trans (integral_on_spans field
      ((ENNReal.continuous_ofReal.comp_continuousOn cont_bound).aemeasurable chamber_open.measurableSet |>.congr eqn'))
  let point := 1 - 8 * target
  have point_mem : point ∈ Icc (-1 : ℝ) 1 := by dsimp [point]; constructor <;> linarith [ht.1, ht.2]
  have qpoint : quarterParam (point : ℝ) = (target : ℂ) := by simp [quarterParam, point]
  let realField (sample : ℝ) (radial angular : ℝ) := etaDensity radial angular *
    ((cofactorFields data target radial angular).multiplier * (cofactorFields data sample radial angular).numerator.re)^2
  let normField (param : ℂ) (radial angular : ℝ) := etaDensity radial angular *
    ((cofactorFields data target radial angular).multiplier * ‖(cofactorFields data (quarterParam param) radial angular).numerator‖)^2
  have value := to_integral (realField target) (fun pos => (family point pos).re ^ 2)
    ((continuous_re.comp_continuousOn (cont point)).pow 2) (eq_real target point qpoint)
  change forcingEnergy data target < _
  change (positiveIntegral 1 1 (realField target)) < _
  rw [← value]
  apply lt_of_le_of_lt (compact_exhaustion _ (ENNReal.ofReal ((351/1000/2^52 : ℝ)^2)) ?_)
  · norm_num
  intro patch sub compact
  apply CompactEllipseEnergy.compact_real_energy compact (fun param => (cont param).mono sub)
    (joint.mono (prod_mono Subset.rfl sub)) (fun pos hp => deriv_formula pos (sub hp)) _ _ point_mem
  · intro root hroot
    let param := AxialSampling.joukowski root
    have identity := to_integral (normField param) (fun pos => ‖family param pos‖ ^ 2) ((cont param).norm.pow 2) (eq_norm param)
    have mass := (envelope target ht).2 _ (quarterParam_ellipse hroot)
    apply (lintegral_mono_set sub).trans
    rw [identity]
    apply mass.le.trans (ENNReal.ofReal_le_ofReal _)
    calc
      (2 : ℝ)^453/20 ≤ 2^453 := div_le_self (by positivity) (by norm_num)
      _ ≤ (2^227)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
  · intro index
    let param : ℂ := Real.cos (angle 128 index)
    have qnode : quarterParam param = (node index : ℂ) := by simp [quarterParam, param, node]
    have identity := to_integral (realField (node index)) (fun pos => (family param pos).re ^ 2) ((continuous_re.comp_continuousOn (cont param)).pow 2)
      (eq_real _ _ qnode)
    apply (lintegral_mono_set sub).trans
    rw [identity]
    exact freeze_node data envelope nodes ht index

end Cartan.MovingQuarterIntegratedTransfer
