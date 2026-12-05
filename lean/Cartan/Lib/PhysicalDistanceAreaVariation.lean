import Cartan.Lib.CompactNormWeightedVariation
import Cartan.Lib.PhysicalDistanceVariationExtension
import Cartan.Lib.PhysicalVariationMeridian
import Cartan.Lib.PhysicalTrialQuadrature

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceAreaVariation

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalVariationMeridian

def variationDensity (dim : ℕ) (center : PhysicalCenter) (height test : Height dim)
    (step : ℝ) (pair : ℝ × ℝ) :=
  (physicalGeometry dim (displacedSection dim center (height + step • test)) pair.1 pair.2).density

theorem graphArea_hasDerivAt {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height test : Height dim} (heightReg : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test)
    (regular : ∀ pair ∈ chamber,
      (physicalGeometry dim (displacedSection dim center height) pair.1 pair.2).metric.PosDef) :
    HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test))
      (calibration dim * ∫ pair in chamber, deriv (fun step => variationDensity dim center height test step pair) 0) 0 := by
  obtain ⟨plot, plotReg, agrees⟩ := PhysicalDistanceVariationExtension.displaced_extension tube heightReg testReg
  let part := fun index arg => fderiv ℝ plot arg (0, PhysicalChamberJets.axis index)
  have partReg (index : Fin 2) : ContDiff ℝ 1 (part index) :=
    (plotReg.fderiv_right (by norm_num)).clm_apply contDiff_const
  have partEq (step : ℝ) (pair : ℝ × ℝ) (member : pair ∈ chamber) (index : Fin 2) :
      derivAxis index (displacedSection dim center (height + step • test)) pair.1 pair.2 = part index (step, pair) := by
    have germ : Function.uncurry (displacedSection dim center (height + step • test)) =ᶠ[𝓝 pair]
        fun pos => plot (step, pos) := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pos hpos
      exact (agrees step pos hpos).symm
    have chain := ((plotReg.differentiable (by norm_num) (step, pair)).hasFDerivAt.comp pair
      (hasFDerivAt_prodMk_right step pair)).congr_of_eventuallyEq germ
    rw [PhysicalChamberJets.axis_eq_fderiv chain.differentiableAt, chain.fderiv]
    rfl
  let field := fun arg => bivector (part 0 arg) (part 1 arg)
  let weight := fun arg => orbitWeight dim (plot arg)
  have fieldReg : ContDiff ℝ 1 field := contDiff_bivector.comp ((partReg 0).prodMk (partReg 1))
  have weightReg : ContDiff ℝ 1 weight := (contDiff_orbitWeight dim).comp (plotReg.of_le (by norm_num))
  let density := fun step (pair : ℝ × ℝ) => ‖field (step, pair)‖ * weight (step, pair)
  have equality (step : ℝ) (pair : ℝ × ℝ) (member : pair ∈ chamber) :
      variationDensity dim center height test step pair = density step pair := by
    rw [variationDensity, density_eq, partEq step pair member 0, partEq step pair member 1]
    exact congrArg (fun pt => ‖field (step, pair)‖ * orbitWeight dim pt) (agrees step pair member).symm
  let box := Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6)
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have inside : chamber ⊆ box := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have nonzero : ∀ᵐ pair ∂(volume : Measure (ℝ × ℝ)).restrict chamber, field (0, pair) ≠ 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) PhysicalTrialQuadrature.chamber_measurable] with pair member zeroEq
    have positive := Real.sqrt_pos.mpr (regular pair member).det_pos
    rw [sqrt_metric_det] at positive
    have partZero (index : Fin 2) : derivAxis index (displacedSection dim center height) pair.1 pair.2 = part index (0, pair) := by
      simpa using partEq 0 pair member index
    rw [partZero 0, partZero 1] at positive
    change 0 < ‖field (0, pair)‖ at positive
    simp [zeroEq] at positive
  have derivative := CompactNormWeightedVariation.hasDerivAt_integral PhysicalTrialQuadrature.chamber_measurable
    compact inside fieldReg weightReg nonzero
  have equalArea (step : ℝ) : graphArea dim center (height + step • test) =
      calibration dim * ∫ pair in chamber, density step pair := by
    have cont : Continuous (density step) := (fieldReg.continuous.norm.mul weightReg.continuous).comp
      (continuous_const.prodMk continuous_id)
    have int : IntegrableOn (density step) chamber := (cont.continuousOn.integrableOn_compact compact).mono_set inside
    have aeEq : variationDensity dim center height test step =ᵐ[PhysicalTrialQuadrature.rectangle] density step :=
      PhysicalTrialQuadrature.ae_interior.mono (equality step)
    have actualInt : Integrable (variationDensity dim center height test step) PhysicalTrialQuadrature.rectangle := by
      apply Integrable.congr _ aeEq.symm
      rw [PhysicalTrialQuadrature.rectangle_eq]
      exact int
    unfold graphArea
    congr 1
    change chamberIntegral (fun beta label => variationDensity dim center height test step (beta, label)) = _
    rw [← PhysicalTrialQuadrature.integral_eq actualInt, PhysicalTrialQuadrature.integral, integral_congr_ae aeEq,
      PhysicalTrialQuadrature.rectangle_eq]
  simp_rw [equalArea]
  have derivEq : (∫ pair in chamber, deriv (fun step => variationDensity dim center height test step pair) 0) =
      ∫ pair in chamber, deriv (fun step => density step pair) 0 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) PhysicalTrialQuadrature.chamber_measurable] with pair member
    rw [show (fun step => variationDensity dim center height test step pair) = (fun step => density step pair)
      from funext fun step => equality step pair member]
  rw [derivEq]
  exact derivative.const_mul _

end Cartan.PhysicalDistanceAreaVariation
