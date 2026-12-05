import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalTrialEnergyComparison
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceEnergyIntegration

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalDistanceHomotopy PhysicalDistanceMassForms

theorem density_bounds {dim : ℕ} (dim_ge : 2 ≤ dim) {center : PhysicalCenter}
    (bounds : ChamberBounds dim center) : ∃ cap : ℝ, 0 ≤ cap ∧ ∀ beta label, interior beta label →
      0 ≤ (geometry dim center beta label).density ∧ (geometry dim center beta label).density ≤ cap := by
  obtain ⟨lower, upper, hlo, hup, cmp⟩ := bounds.comparison
  refine ⟨upper, hup.le, ?_⟩
  intro beta label inside
  have rad := PhysicalTrialEnergyComparison.radialWeight_bounds dim_ge inside.1
  have ang := PhysicalTrialEnergyComparison.angle_bounds inside.2
  have pos : 0 ≤ sourceDensity dim beta label := mul_nonneg rad.1 ang.1
  have one : sourceDensity dim beta label ≤ 1 := (mul_le_of_le_one_right rad.1 ang.2.1).trans rad.2.1
  exact ⟨(mul_nonneg hlo.le pos).trans (cmp beta label inside).1,
    (cmp beta label inside).2.1.trans (mul_le_of_le_one_right hup.le one)⟩

theorem center_integrands_continuous {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (height : SignedHeight dim center) :
    ContinuousOn (fun point : ℝ × ℝ => (geometry dim center point.1 point.2).density *
      sectionHeight dim center height.val point.1 point.2 ^ 2) chamber ∧
    ContinuousOn (fun point : ℝ × ℝ => (geometry dim center point.1 point.2).density *
      quadratic (geometry dim center point.1 point.2).metric⁻¹
        (sectionJet dim center height.val point.1 point.2)) chamber := by
  have reg : SignedC2 dim center height.val := height.property
  let scalar := Function.uncurry (sectionHeight dim center height.val)
  have smooth (point : ℝ × ℝ) (inside : point ∈ chamber) : ContDiffAt ℝ 2 scalar point :=
    reg.regular.contDiffAt.comp point <| ((Polar.contDiff_sectionPoint dim).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt.comp point
      ((PhysicalSectionRealization.section_contDiffAt tube inside).of_le (by decide))
  have valueCont : ContinuousOn scalar chamber := fun point inside => (smooth point inside).continuousAt.continuousWithinAt
  have jetCont (axis : Fin 2) : ContinuousOn
      (fun point : ℝ × ℝ => sectionJet dim center height.val point.1 point.2 axis) chamber := by
    intro point inside
    have atPoint := smooth point inside
    apply ContinuousAt.continuousWithinAt
    apply ((atPoint.fderiv_right (m := 1) (by decide)).continuousAt.clm_apply continuousAt_const).congr_of_eventuallyEq
    exact PhysicalChamberJets.axis_germ atPoint (by decide) axis
  have entries (row col : Fin 2) : ContinuousOn
      (fun point : ℝ × ℝ => (geometry dim center point.1 point.2).metric⁻¹ row col) chamber :=
    (continuous_apply col).comp_continuousOn ((continuous_apply row).comp_continuousOn bounds.regular.2.1)
  refine ⟨bounds.regular.1.mul (valueCont.pow 2), bounds.regular.1.mul ?_⟩
  simp only [quadratic, dotProduct, mulVec, Fin.sum_univ_two]
  exact ((jetCont 0).mul (((entries 0 0).mul (jetCont 0)).add ((entries 0 1).mul (jetCont 1)))).add
    ((jetCont 1).mul (((entries 1 0).mul (jetCont 0)).add ((entries 1 1).mul (jetCont 1))))

theorem integrable_of_chamber_bound {field : ℝ × ℝ → ℝ} (cont : ContinuousOn field chamber)
    {cap : ℝ} (bounded : ∀ point ∈ chamber, 0 ≤ field point ∧ field point ≤ cap) :
    Integrable field rectangle := by
  have measurable : AEStronglyMeasurable field rectangle := by
    rw [rectangle_eq]
    exact cont.aestronglyMeasurable chamber_measurable
  apply Integrable.of_bound measurable cap
  filter_upwards [ae_interior] with point inside
  simpa only [Real.norm_eq_abs, abs_of_nonneg (bounded point inside).1] using (bounded point inside).2

theorem chamber_le_integral {field major : ℝ × ℝ → ℝ} (finite : Integrable major rectangle)
    (bound : ∀ point ∈ chamber, 0 ≤ field point ∧ field point ≤ major point) :
    chamberIntegral (fun beta label => field (beta, label)) ≤ ∫ point, major point ∂rectangle := by
  rw [integral_prod _ finite, chamberIntegral, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo]
  have radial : ∀ᵐ beta ∂(segment radialEnd), beta ∈ Ioo 0 radialEnd := ae_restrict_mem measurableSet_Ioo
  have angular : ∀ᵐ label ∂(segment angleEnd), label ∈ Ioo 0 angleEnd := ae_restrict_mem measurableSet_Ioo
  refine integral_mono_of_nonneg ?_ finite.integral_prod_left ?_
  · filter_upwards [radial] with beta hbeta
    rw [Pi.zero_apply, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (angular.mono fun label hlabel => (bound _ ⟨hbeta, hlabel⟩).1)
  · filter_upwards [radial, finite.prod_right_ae] with beta hbeta innerFinite
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    exact integral_mono_of_nonneg (angular.mono fun label hlabel => (bound _ ⟨hbeta, hlabel⟩).1)
      innerFinite (angular.mono fun label hlabel => (bound _ ⟨hbeta, hlabel⟩).2)

end Cartan.PhysicalDistanceEnergyIntegration
