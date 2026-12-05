import Cartan.Lib.PhysicalDistanceMassForms
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.PolarSectionBlocks
import Cartan.Lib.PhysicalTrialEnergyComparison

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalSignedMassPairing

open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalChamberForms
open PhysicalSectionRealization PhysicalTrialQuadrature PhysicalTrialEnergyComparison

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

abbrev closedChamber := Icc (0 : ℝ) radialEnd ×ˢ Icc (0 : ℝ) angleEnd

def restrictHeight (dim : ℕ) (center : PhysicalCenter) : SignedHeight dim center →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun height point := sectionHeight dim center height.val point.1 point.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_model [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) : ∃ model : ℝ × ℝ → ℝ, ContDiff ℝ 2 model ∧
      EqOn (restrictHeight dim center height) model closedChamber := by
  obtain ⟨extension, smooth, agrees⟩ := section_extension tube
  have regular : SignedC2 dim center height.val := height.property
  refine ⟨height.val ∘ Polar.sectionPoint dim ∘ extension, regular.regular.comp
    (((Polar.contDiff_sectionPoint dim).of_le (by norm_num)).comp (smooth.of_le (by norm_num))), ?_⟩
  intro point hp
  change height.val (Polar.sectionPoint dim (physicalPoint center point.1 point.2)) =
    height.val (Polar.sectionPoint dim (extension point))
  rw [agrees point.1 hp.1 point.2 ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩]

theorem chamber_subset_closed : chamber ⊆ closedChamber :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem density_bounds (dim_ge : 2 ≤ dim) (bounds : ChamberBounds dim center) :
    ∃ upper : ℝ, 0 ≤ upper ∧ ∀ point ∈ chamber,
      0 ≤ (geometry dim center point.1 point.2).density ∧ (geometry dim center point.1 point.2).density ≤ upper := by
  obtain ⟨lower, upper, hl, hu, comp⟩ := bounds.comparison
  refine ⟨upper, hu.le, fun point hp => ?_⟩
  obtain ⟨hr, hr', _⟩ := radialWeight_bounds dim_ge hp.1
  obtain ⟨ha, ha', _⟩ := angle_bounds hp.2
  obtain ⟨lo, hi, _⟩ := comp _ _ hp
  exact ⟨(mul_nonneg hl.le (mul_nonneg hr ha)).trans lo,
    hi.trans (mul_le_of_le_one_right hu.le (mul_le_one₀ hr' ha ha'))⟩

theorem integrable_weighted_of_bounded (dim_ge : 2 ≤ dim) (bounds : ChamberBounds dim center)
    {field : ℝ × ℝ → ℝ} (cont : ContinuousOn field chamber) {bound : ℝ}
    (bounded : ∀ point ∈ chamber, |field point| ≤ bound) :
    Integrable (fun point : ℝ × ℝ => (geometry dim center point.1 point.2).density * field point) rectangle := by
  obtain ⟨upper, hu, weights⟩ := density_bounds dim_ge bounds
  apply (integrable_const (upper * bound) (μ := rectangle)).mono'
  · rw [rectangle_eq]
    exact (bounds.regular.1.mul cont).aestronglyMeasurable chamber_measurable
  filter_upwards [ae_interior] with point hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weights point hp).1]
  exact mul_le_mul (weights point hp).2 (bounded point hp) (abs_nonneg _) hu

def massIntegrand (left right : SignedHeight dim center) (point : ℝ × ℝ) :=
  (geometry dim center point.1 point.2).density *
    (restrictHeight dim center left point * restrictHeight dim center right point)

theorem mass_integrable [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (left right : SignedHeight dim center) :
    Integrable (massIntegrand left right) rectangle := by
  obtain ⟨first, hs, he⟩ := restriction_model tube left
  obtain ⟨second, ht, hf⟩ := restriction_model tube right
  have cont : ContinuousOn (fun p => restrictHeight dim center left p * restrictHeight dim center right p)
      closedChamber := (hs.continuous.continuousOn.congr he).mul (ht.continuous.continuousOn.congr hf)
  obtain ⟨bound, boundAt⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cont
  exact integrable_weighted_of_bounded dim_ge bounds (cont.mono chamber_subset_closed)
    (fun p hp => boundAt p (chamber_subset_closed hp))

theorem mass_integral [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (left right : SignedHeight dim center) :
    massPair left right = calibration dim * ∫ point, massIntegrand left right point ∂rectangle := by
  exact congrArg (calibration dim * ·) (integral_eq (mass_integrable dim_ge tube bounds left right)).symm

theorem calibration_pos (dim : ℕ) : 0 < calibration dim := by
  unfold calibration
  split <;> positivity

theorem mass_diagonal_nonneg [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (height : SignedHeight dim center) : 0 ≤ massPair height height := by
  rw [mass_integral dim_ge tube bounds]
  apply mul_nonneg (calibration_pos dim).le (integral_nonneg_of_ae _)
  obtain ⟨_, _, weights⟩ := density_bounds dim_ge bounds
  filter_upwards [ae_interior] with point hp
  exact mul_nonneg (weights point hp).1 (mul_self_nonneg _)

theorem mass_comm (left right : SignedHeight dim center) : massPair left right = massPair right left := by
  unfold massPair
  simp only [mul_comm (sectionHeight dim center left.val _ _)]

def massForm [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) : SignedHeight dim center →ₗ[ℝ] SignedHeight dim center →ₗ[ℝ] ℝ := by
  have addRight (left first second : SignedHeight dim center) :
      massPair left (first + second) = massPair left first + massPair left second := by
    simp only [mass_integral dim_ge tube bounds]
    rw [← mul_add, ← integral_add (mass_integrable dim_ge tube bounds _ _) (mass_integrable dim_ge tube bounds _ _)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp [massIntegrand, mul_add]
  have scaleRight (left : SignedHeight dim center) (scalar : ℝ) (right : SignedHeight dim center) :
      massPair left (scalar • right) = scalar • massPair left right := by
    simp only [mass_integral dim_ge tube bounds, smul_eq_mul]
    rw [mul_left_comm scalar, ← integral_const_mul scalar]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp [massIntegrand]; ring
  exact LinearMap.mk₂ ℝ massPair
    (fun first second right => by rw [mass_comm, addRight, mass_comm right first, mass_comm right second])
    (fun scalar first right => by rw [mass_comm, scaleRight, mass_comm right first]) addRight
    (fun scalar left right => scaleRight left scalar right)

@[simp] theorem massForm_apply [NeZero dim] (dim_ge : 2 ≤ dim) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (left right : SignedHeight dim center) :
    massForm dim_ge tube bounds left right = massPair left right := rfl

end Cartan.PhysicalSignedMassPairing
