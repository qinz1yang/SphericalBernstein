import Cartan.Lib.MeridianAreaBivector
import Cartan.Lib.PhysicalSectionGraphVariation
import Cartan.Lib.PhysicalTrialQuadrature
import Cartan.Lib.SymmetricWeightedNormVariation

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.PhysicalChamberAreaDerivative

open PhysicalChamberForms MeridianAreaBivector PhysicalDistanceHomotopy SymmetricWeightedNormVariation

abbrev box := Icc (0 : ℝ) (Real.pi / 2) ×ˢ Icc (0 : ℝ) (Real.pi / 6)

theorem subset_box : chamber ⊆ box := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

def timeRate {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : ℝ × Plane → Target) (point : Plane) : Target := fderiv ℝ field (0, point) (1, 0)

theorem timeRate_spec {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : ℝ × Plane → Target} (reg : ContDiff ℝ 1 field) (point : Plane) :
    HasDerivAt (fun step => field (step, point)) (timeRate field point) 0 :=
  ((reg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 point)))

def density (dim : ℕ) (family : ℝ × Plane → Vec 4) (data : ℝ × Plane) : ℝ :=
  ‖oriented family data‖ * orbitWeight dim (family data)

def firstVariation (dim : ℕ) (family : ℝ × Plane → Vec 4) (point : Plane) : ℝ :=
  rate (oriented family (0, point)) (timeRate (oriented family) point)
    (orbitWeight dim (family (0, point))) (timeRate (orbitWeight dim ∘ family) point)

theorem density_continuous {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (dim : ℕ) :
    Continuous (density dim family) := (oriented_regular reg).continuous.norm.mul ((orbitWeight_smooth dim).continuous.comp reg.continuous)

theorem density_integrable {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (dim : ℕ) (step : ℝ) :
    IntegrableOn (fun point => density dim family (step, point)) chamber :=
  (ContinuousOn.integrableOn_compact box_compact ((density_continuous reg dim).comp (continuous_const.prodMk continuous_id)).continuousOn).mono_set subset_box

theorem centered_area_deriv {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (dim : ℕ) :
    HasDerivAt (fun step : ℝ => ((∫ point in chamber, density dim family (step, point)) -
      ∫ point in chamber, density dim family (-step, point)) / 2)
      (∫ point in chamber, firstVariation dim family point) 0 := by
  let reverse := fun data : ℝ × Plane => (-data.1, data.2)
  let central := fun data : ℝ × Plane => (density dim family data - density dim family (reverse data)) / 2
  have normLip := lipschitzWith_one_norm.locallyLipschitz.comp (oriented_regular reg).locallyLipschitz
  have weightReg : ContDiff ℝ 1 (orbitWeight dim ∘ family) := ((orbitWeight_smooth dim).of_le (by simp)).comp (reg.of_le (by decide))
  have multReg : ContDiff ℝ 1 (fun pair : ℝ × ℝ => pair.1 * pair.2) := contDiff_fst.mul contDiff_snd
  have densityLip : LocallyLipschitz (density dim family) := multReg.locallyLipschitz.comp (normLip.prodMk weightReg.locallyLipschitz)
  have reverseReg : ContDiff ℝ 1 reverse := contDiff_fst.neg.prodMk contDiff_snd
  have differenceReg : ContDiff ℝ 1 (fun pair : ℝ × ℝ => (pair.1 - pair.2) / 2) := (contDiff_fst.sub contDiff_snd).div_const _
  have centerLip : LocallyLipschitz central := differenceReg.locallyLipschitz.comp
    (densityLip.prodMk (densityLip.comp reverseReg.locallyLipschitz))
  let block := Icc (-(1 : ℝ)) 1 ×ˢ box
  have blockCompact : IsCompact block := isCompact_Icc.prod box_compact
  obtain ⟨bound, uniform⟩ := centerLip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact blockCompact
  have boundFin : volume chamber ≠ ⊤ := ((measure_mono subset_box).trans_lt box_compact.measure_lt_top).ne
  have measurable : Measurable (firstVariation dim family) := by
    have insertReg : Continuous (fun point : Plane => ((0 : ℝ), point)) := continuous_const.prodMk continuous_id
    have bladeCont := (oriented_regular reg).continuous.comp insertReg
    have bladeDeriv := (((oriented_regular reg).continuous_fderiv one_ne_zero).comp insertReg).clm_apply
      (continuous_const (y := ((1, 0) : ℝ × Plane)))
    have weightCont := weightReg.continuous.comp insertReg
    have weightDeriv := ((weightReg.continuous_fderiv one_ne_zero).comp insertReg).clm_apply
      (continuous_const (y := ((1, 0) : ℝ × Plane)))
    exact (weightDeriv.mul bladeCont.norm).measurable.add (weightCont.measurable.mul
      ((bladeCont.inner bladeDeriv).measurable.div bladeCont.norm.measurable))
  have derivative := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict chamber)
    (F := fun step point => central (step, point)) (F' := firstVariation dim family)
    (bound := fun _ => (bound : ℝ)) (Icc_mem_nhds (by norm_num : -(1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (fun step => (centerLip.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
    (by simp [central, reverse]) measurable.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ := volume) PhysicalTrialQuadrature.chamber_measurable] with point member
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro left hl right hr
      simpa [Prod.dist_eq] using (lipschitzOnWith_iff_dist_le_mul.mp uniform) (left, point) ⟨hl, subset_box member⟩
        (right, point) ⟨hr, subset_box member⟩)
    (integrableOn_const boundFin) (Eventually.of_forall (fun point =>
      centered_hasDerivAt (timeRate_spec (oriented_regular reg) point) (timeRate_spec weightReg point)))
  apply derivative.2.congr_of_eventuallyEq
  filter_upwards with step
  change _ = ∫ point in chamber, (density dim family (step, point) - density dim family (-step, point)) / 2
  rw [integral_div, integral_sub (density_integrable reg dim step) (density_integrable reg dim (-step))]

theorem graphArea_eq {dim : ℕ} {center : PhysicalCenter} {height test : Height dim}
    {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (agrees : ∀ step : ℝ, ∀ pair ∈ chamber,
      family (step, pair) = displacedSection dim center (height + step • test) pair.1 pair.2) (step : ℝ) :
    graphArea dim center (height + step • test) = calibration dim * ∫ point in chamber, density dim family (step, point) := by
  let raw := fun pair : Plane => (physicalGeometry dim (displacedSection dim center (height + step • test)) pair.1 pair.2).density
  have same : EqOn raw (fun point => density dim family (step, point)) chamber := by
    intro point member
    apply family_density reg dim step
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with pos inside
    exact (agrees step pos inside).symm
  have ae : raw =ᵐ[volume.restrict chamber] (fun point => density dim family (step, point)) :=
    (ae_restrict_iff' PhysicalTrialQuadrature.chamber_measurable).mpr (Eventually.of_forall (fun _ member => same member))
  have intg : Integrable raw PhysicalTrialQuadrature.rectangle := by
    rw [PhysicalTrialQuadrature.rectangle_eq]
    exact (density_integrable reg dim step).congr ae.symm
  change calibration dim * chamberIntegral (fun beta label => raw (beta, label)) = _
  rw [← PhysicalTrialQuadrature.integral_eq intg, PhysicalTrialQuadrature.integral, PhysicalTrialQuadrature.rectangle_eq,
    integral_congr_ae ae]

theorem signed_first_variation_zero {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height test : Height dim} (solution : Solves dim center 1 height) (signed : SignedC2 dim center test) :
    ∃ family : ℝ × Plane → Vec 4, ContDiff ℝ 2 family ∧
      (∀ step : ℝ, ∀ pair ∈ chamber, family (step, pair) = displacedSection dim center (height + step • test) pair.1 pair.2) ∧
      (∫ point in chamber, firstVariation dim family point) = 0 := by
  obtain ⟨family, reg, agrees⟩ := PhysicalSectionGraphVariation.variation_extension tube solution.1.regular signed.regular
  refine ⟨family, reg, agrees, ?_⟩
  have hd : HasDerivAt (fun step : ℝ => graphArea dim center (height + step • test)) 0 0 := by simpa using solution.2 test signed
  have scale : calibration dim ≠ 0 := by unfold calibration; split <;> positivity
  let area := fun step => ∫ point in chamber, density dim family (step, point)
  have geometric : HasDerivAt area 0 0 := by
    have normed := hd.div_const (calibration dim)
    rw [zero_div] at normed
    apply normed.congr_of_eventuallyEq
    filter_upwards with step
    simp [area, graphArea_eq reg agrees, scale]
  have reversed : HasDerivAt (fun step : ℝ => area (-step)) 0 0 := by
    simpa [Function.comp_def] using (show HasDerivAt area 0 (-(0 : ℝ)) by simpa using geometric).comp (0 : ℝ) (hasDerivAt_id' 0).neg
  have zero := (geometric.sub reversed).div_const 2
  simpa using (centered_area_deriv reg dim).unique zero

end Cartan.PhysicalChamberAreaDerivative
