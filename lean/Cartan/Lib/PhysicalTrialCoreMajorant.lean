import Cartan.Lib.PhysicalTrialCoreFunctions
import Cartan.Lib.PhysicalTrialEnergyComparison

noncomputable section

open Real Set MeasureTheory
open scoped ContDiff

namespace Cartan.PhysicalTrialCoreMajorant

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalTrialEnergyComparison
open ChamberTrialCutoff ChamberTrialClipEnergy PhysicalTrialRadialProfiles PhysicalTrialCoreFunctions

theorem sequence_majorant {dim : ℕ} (dim_ge : 2 ≤ dim) {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) :
    ∃ major : ℝ × ℝ → ℝ, Integrable major rectangle ∧ ∀ index point, interior point.1 point.2 →
    sourceEnergy dim (testSeq scale row index) point ≤ major point := by
  obtain ⟨bound, hb, hdiff⟩ := exists_transition_bound
  obtain ⟨cap, hc, hcap⟩ := approx_bound hs row
  let radialBound := envelope radialEnd bound (cap ^ 2) (cap ^ 2)
  let angleBound := envelope angleEnd bound 9 3
  refine ⟨fun p => radialBound p.1 + cap ^ 2 * angleBound p.2 + cap ^ 2,
    (((envelope_integrable (right := radialEnd) (by positivity) bound _ _).comp_fst (segment angleEnd)).add
      (((envelope_integrable (right := angleEnd) (by positivity) bound _ _).comp_snd (segment radialEnd)).const_mul _)).add
      (integrable_const _), ?_⟩
  intro index point hin
  rcases point with ⟨beta, label⟩
  obtain ⟨hbeta, hlabel⟩ := hin
  change beta ∈ Ioo 0 radialEnd at hbeta
  change label ∈ Ioo 0 angleEnd at hlabel
  obtain ⟨hr0, hr1, hrL, hrR⟩ := radialWeight_bounds dim_ge hbeta
  obtain ⟨ha0, ha1, haL, haR⟩ := angle_bounds hlabel
  let radius := radial scale row index
  let angle := angular index
  let raw := approx scale row index
  have hraw := approx_smooth hs row index
  obtain ⟨hval, hvel⟩ := hcap index beta ⟨hbeta.1.le, hbeta.2.le⟩
  have sq_of {value bound : ℝ} (h : |value| ≤ bound) : value ^ 2 ≤ bound ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hrad : radialWeight dim beta * deriv radius beta ^ 2 ≤ radialBound beta := by
    apply clip_energy hbeta hr0 (sq_nonneg cap) hb hdiff ((hraw.differentiable (by decide)) beta)
    · exact (mul_le_of_le_one_left (sq_nonneg _) hr1).trans (sq_of hvel)
    · simpa only [mul_comm (cap ^ 2)] using mul_le_mul hrL (sq_of hval) (sq_nonneg _) hbeta.1.le
    · simpa only [mul_comm (cap ^ 2)] using mul_le_mul hrR (sq_of hval) (sq_nonneg _) (sub_nonneg.mpr hbeta.2.le)
  have hang : cos (3 * label) * deriv angle label ^ 2 ≤ angleBound label := by
    apply clip_energy hlabel ha0 (by norm_num : (0 : ℝ) ≤ 3) hb hdiff ((wave_smooth.differentiable (by decide)) label)
    · rw [wave_deriv]
      apply (mul_le_of_le_one_left (sq_nonneg _) ha1).trans
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
    · exact haL
    · exact haR
  have hrv : radius beta ^ 2 ≤ cap ^ 2 := sq_of ((clip_abs_le radialEnd index raw beta).trans hval)
  have hav : angle label ^ 2 ≤ 1 := by
    have hh := (clip_abs_le angleEnd index wave label).trans (abs_sin_le_one (3 * label))
    change clip angleEnd index wave label ^ 2 ≤ 1
    simpa only [one_pow] using sq_of hh
  have hradSmooth := clip_smooth hraw radialEnd index
  have hangSmooth := clip_smooth wave_smooth angleEnd index
  have jzero : jet (testSeq scale row index) (beta, label) 0 = deriv radius beta * angle label :=
    (((hradSmooth.differentiable (by decide)) beta).hasDerivAt.mul_const (angle label)).deriv
  have jone : jet (testSeq scale row index) (beta, label) 1 = radius beta * deriv angle label :=
    (((hangSmooth.differentiable (by decide)) label).hasDerivAt.const_mul (radius beta)).deriv
  have hsin : 0 < sin beta := sin_pos_of_pos_of_lt_pi hbeta.1 (by
    change beta ∈ Ioo 0 (π / 2) at hbeta; linarith [hbeta.2, pi_pos])
  have hcos : 0 ≤ cos beta := (cos_pos_of_mem_Ioo (show beta ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [hbeta.1, pi_pos], hbeta.2⟩)).le
  let scaleAng := sin beta ^ 2 * cos beta ^ (dim - 1)
  have hsang0 : 0 ≤ scaleAng := mul_nonneg (sq_nonneg _) (pow_nonneg hcos _)
  have hsang1 : scaleAng ≤ 1 := mul_le_one₀ (pow_le_one₀ hsin.le (sin_le_one _)) (pow_nonneg hcos _)
    (pow_le_one₀ hcos (cos_le_one _))
  have heq : sourceEnergy dim (testSeq scale row index) (beta, label) =
      (radialWeight dim beta * deriv radius beta ^ 2) * (cos (3 * label) * angle label ^ 2) +
      (scaleAng * radius beta ^ 2) * (cos (3 * label) * deriv angle label ^ 2) +
      (radialWeight dim beta * cos (3 * label)) * radius beta ^ 2 * angle label ^ 2 := by
    dsimp only [sourceEnergy, jetSquare, sourceDensity, Prod.fst, Prod.snd]
    rw [jzero, jone]
    change _ * (_ + (radius beta * angle label) ^ 2) = _
    dsimp only [scaleAng, radialWeight]
    field_simp [hsin.ne']
  rw [heq]
  apply add_le_add (add_le_add _ _) _
  · exact (mul_le_of_le_one_right (mul_nonneg hr0 (sq_nonneg _)) (mul_le_one₀ ha1 (sq_nonneg _) hav)).trans hrad
  · exact mul_le_mul ((mul_le_of_le_one_left (sq_nonneg _) hsang1).trans hrv) hang
      (mul_nonneg ha0 (sq_nonneg _)) (sq_nonneg _)
  · exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hr0 ha0) (sq_nonneg _)) hav).trans
      ((mul_le_of_le_one_left (sq_nonneg _) (mul_le_one₀ hr1 ha0 ha1)).trans hrv)

end Cartan.PhysicalTrialCoreMajorant
