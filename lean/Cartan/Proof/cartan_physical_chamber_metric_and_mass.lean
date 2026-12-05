import Cartan.Spec.cartan_physical_chamber_metric_and_mass
import Cartan.Lib.PhysicalChamberCoefficientContinuity
import Cartan.Lib.PhysicalMeridianTangentBounds
import Cartan.Lib.PhysicalChamberMassTransfer

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.Proof

open PhysicalChamberForms PhysicalChamberOrbitChords PhysicalChamberOrbitSigns
open PhysicalChamberJets PhysicalSectionRealization PhysicalMeridianMatrixBounds PhysicalMeridianTangentBounds

private def densityFactor (dim : ℕ) (bound : ℝ) := bound ^ 2 * bound ^ 3 * bound ^ (dim - 1)

private theorem density_bounds {dim : ℕ} {center : PhysicalCenter} {beta label lower upper : ℝ}
    (member : interior beta label) (lo : 0 < lower) (hi : 0 < upper) (bounds : SectionBounds center lower upper)
    (positive : 0 < physicalPoint center beta label 2 ∧ ∀ index, 0 < gap (physicalPoint center beta label).ofLp index)
    (areaLo : lower ^ 2 * Real.sin beta ≤ √(geometry dim center beta label).metric.det)
    (areaHi : √(geometry dim center beta label).metric.det ≤ upper ^ 2 * Real.sin beta) :
    Compared (densityFactor dim lower) (densityFactor dim upper) (sourceDensity dim beta label)
      (geometry dim center beta label).density := by
  let src := reference (beta, label)
  let point := physicalPoint center beta label
  have href (index : Fin 3) : 0 < gap src.ofLp index := reference_gaps_pos member.1 ⟨member.2.1.le, member.2.2⟩ index
  have gapCompare (index : Fin 3) : Compared lower upper (gap src.ofLp index) (gap point.ofLp index) := by
    have compare := bounds.gaps (beta, label) (mem_box member) index
    change Compared lower upper |gap src.ofLp index| |gap point.ofLp index| at compare
    rwa [abs_of_pos (href index), abs_of_pos (positive.2 index)] at compare
  have axialCompare : Compared lower upper (Real.cos beta) (point 2) := by
    simpa only [abs_of_pos (cos_beta_pos member.1), abs_of_pos positive.1] using
      bounds.axial (beta, label) (mem_box member)
  have prodLo : lower ^ 3 * (∏ index, gap src.ofLp index) ≤ ∏ index, gap point.ofLp index := by
    simpa [Finset.prod_mul_distrib] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun index _ => mul_nonneg lo.le (href index).le) (fun index _ => (gapCompare index).1)
  have prodHi : (∏ index, gap point.ofLp index) ≤ upper ^ 3 * ∏ index, gap src.ofLp index := by
    simpa [Finset.prod_mul_distrib] using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun index _ => (positive.2 index).le) (fun index _ => (gapCompare index).2)
  have factor (bound : ℝ) : densityFactor dim bound * sourceDensity dim beta label =
      (bound ^ 2 * Real.sin beta) * (bound ^ 3 * ∏ index, gap src.ofLp index) * (bound * Real.cos beta) ^ (dim - 1) := by
    rw [show (∏ index, gap src.ofLp index) = _ from reference_gap_product beta label]
    simp only [densityFactor, sourceDensity, mul_pow]
    ring
  have srcProd := Finset.prod_nonneg (s := Finset.univ) (fun index _ => (href index).le)
  have imgProd := Finset.prod_nonneg (s := Finset.univ) (fun index _ => (positive.2 index).le)
  have radius := sin_beta_pos member.1
  have axial := cos_beta_pos member.1
  change densityFactor dim lower * _ ≤ √(geometry dim center beta label).metric.det *
    (∏ index, gap point.ofLp index) * point 2 ^ (dim - 1) ∧ _ ≤ densityFactor dim upper * _
  rw [factor lower, factor upper]
  constructor
  · exact mul_le_mul (mul_le_mul areaLo prodLo (mul_nonneg (by positivity) srcProd) (Real.sqrt_nonneg _))
      (pow_le_pow_left₀ (mul_nonneg lo.le axial.le) axialCompare.1 _) (by positivity) (mul_nonneg (Real.sqrt_nonneg _) imgProd)
  · exact mul_le_mul (mul_le_mul areaHi prodHi imgProd (by positivity))
      (pow_le_pow_left₀ positive.1.le axialCompare.2 _) (pow_nonneg positive.1.le _) (by positivity)

set_option maxHeartbeats 1500000 in
theorem cartan_physical_chamber_metric_and_mass : Cartan.Spec.cartan_physical_chamber_metric_and_mass := by
  intro dim center normal dimension _ tube graph _ mass
  letI : NeZero dim := ⟨by omega⟩
  obtain ⟨lower, upper, lo, hi, bounds⟩ := section_bounds tube
  have coefficient (pair : ℝ × ℝ) (member : pair ∈ chamber) :=
    coeff_bounds (sin_beta_pos member.1) (sq_pos_of_pos lo) (sq_pos_of_pos hi)
      (metric := (geometry dim center pair.1 pair.2).metric)
      (real_inner_comm (derivAxis 0 (physicalPoint center) pair.1 pair.2) (derivAxis 1 (physicalPoint center) pair.1 pair.2))
      (tangent_controls tube lo hi bounds member)
  have signs (pair : ℝ × ℝ) (member : pair ∈ chamber) := signed_factors (beta := pair.1) (label := pair.2) tube lo bounds member
  have regular (pair : ℝ × ℝ) (member : pair ∈ chamber) :=
    PhysicalChamberCoefficientContinuity.regular_at (dim := dim) (points := physicalPoint center) (pair := pair)
      (section_contDiffAt tube member) ((PhysicalChamberCoefficientContinuity.normal_continuousOn tube).continuousAt
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds member)) (coefficient pair member).1.ne' (signs pair member).1.ne'
      (fun index => ((signs pair member).2 index).ne')
  obtain ⟨volume, traceSq⟩ := PhysicalChamberMassTransfer.calibrated_moments mass
  refine ⟨⟨fun pair member => (regular pair member).1.continuousWithinAt,
      fun pair member => (regular pair member).2.1.continuousWithinAt,
      fun pair member => (regular pair member).2.2.continuousWithinAt⟩, ?_, curvature_bounds tube graph, volume, traceSq⟩
  let dualLo := lower ^ 2 / (upper ^ 2) ^ 2
  let dualHi := upper ^ 2 / (lower ^ 2) ^ 2
  refine ⟨min (densityFactor dim lower) dualLo, max (densityFactor dim upper) dualHi,
    lt_min (by dsimp [densityFactor]; positivity) (by dsimp [dualLo]; positivity),
    lt_max_of_lt_left (by dsimp [densityFactor]; positivity), ?_⟩
  intro beta label member
  have coef := coefficient (beta, label) member
  have den := density_bounds member lo hi bounds (signs (beta, label) member) coef.2.1 coef.2.2.1
  have srcNonneg : 0 ≤ sourceDensity dim beta label := by
    unfold sourceDensity
    have hb := sin_beta_pos member.1
    have hc := cos_beta_pos member.1
    have hz : 0 < Real.cos (3 * label) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [member.2.1, Real.pi_pos], by linarith [member.2.2]⟩
    positivity
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) srcNonneg).trans den.1,
    den.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) srcNonneg), fun jet => ?_⟩
  have sqNonneg : 0 ≤ jet 0 ^ 2 + (jet 1 / Real.sin beta) ^ 2 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) sqNonneg).trans (coef.2.2.2 jet).1,
    (coef.2.2.2 jet).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) sqNonneg)⟩

end Cartan.Proof
