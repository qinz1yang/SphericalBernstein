import Cartan.Spec.cartan_physical_distance_mass_gap_l2
import Cartan.Spec.cartan_physical_distance_fiber_coordinates
import Cartan.Spec.cartan_parallel_area_gated_fiber_estimates
import Cartan.Spec.cartan_physical_distance_signed_core_mass_counts
import Cartan.Spec.cartan_physical_distance_averaged_area_form
import Cartan.Spec.spectral_two_sided_mass_gap_of_form_comparisons
import Cartan.Spec.cartan_physical_distance_graph_energy_comparison

namespace Cartan.Glue

open Cartan.PhysicalDistanceMassForms

theorem cartan_physical_distance_mass_gap_l2 :
    Cartan.Spec.cartan_physical_distance_fiber_coordinates →
    Cartan.Spec.cartan_parallel_area_gated_fiber_estimates →
    Cartan.Spec.cartan_physical_distance_signed_core_mass_counts →
    Cartan.Spec.cartan_physical_distance_averaged_area_form →
    Cartan.Spec.spectral_two_sided_mass_gap_of_form_comparisons →
    Cartan.Spec.cartan_physical_distance_graph_energy_comparison →
    Cartan.Spec.cartan_physical_distance_mass_gap_l2 := by
  intro coordinates fiberEstimates core averaged gap graph dim center normal hdim tube chamber upper
    lower time height solves gate
  obtain ⟨model, agrees⟩ := coordinates dim center normal hdim tube chamber
  have hsize : dim + 4 = 8 ∨ dim + 4 = 10 := by rcases hdim with rfl | rfl <;> norm_num
  have fiber := fiberEstimates (dim + 4) hsize
  let signed : SignedHeight dim center := ⟨height, solves.1⟩
  obtain ⟨mass, hmass, massNonneg, upperCount, lowerCount⟩ :=
    core dim center normal hdim tube chamber upper lower
  obtain ⟨form, symmetry, diagonal, residual⟩ :=
    averaged dim center normal hdim tube chamber model agrees fiber time signed solves gate
  obtain ⟨potentialBound, graphBound⟩ :=
    graph dim center normal hdim tube chamber model agrees fiber signed gate
  let force := traceBound dim
  have forceNonneg : 0 ≤ force := by
    change 0 ≤ traceBound dim
    unfold traceBound
    split <;> norm_num
  have residualMass (test : SignedHeight dim center) :
      |form signed test| ≤ force * Real.sqrt (mass test test) := by
    rw [hmass]
    exact (residual test).2
  have sqrtBound := gap (SignedHeight dim center) 2 gradientEnergy potentialEnergy mass form
    massNonneg symmetry upperCount lowerCount diagonal signed force forceNonneg residualMass
  have sqrtBound' : Real.sqrt (mass signed signed) ≤ (51 / 100) * force :=
    sqrtBound.trans (mul_le_mul_of_nonneg_right (by norm_num) forceNonneg)
  have massBound : mass signed signed ≤ ((51 / 100) * force) ^ 2 := by
    calc
      mass signed signed = (Real.sqrt (mass signed signed)) ^ 2 :=
        (Real.sq_sqrt (massNonneg signed)).symm
      _ ≤ ((51 / 100) * force) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrtBound' 2
  have loadBound := (le_abs_self (form signed signed)).trans
    ((residualMass signed).trans (mul_le_mul_of_nonneg_left sqrtBound' forceNonneg))
  have diagLower := (abs_le.mp (diagonal signed)).1
  rw [← hmass signed signed] at potentialBound graphBound
  have gradientBound : gradientEnergy signed ≤
      ((257 * 4393 * (51 / 100 : ℝ) ^ 2 + 256 * (51 / 100)) / 255) * force ^ 2 := by
    have potentialBound' := potentialBound.trans
      (mul_le_mul_of_nonneg_left massBound (by norm_num : (0 : ℝ) ≤ 4393))
    linarith only [diagLower, loadBound, potentialBound']
  have combined := add_le_add
    (mul_le_mul_of_nonneg_left gradientBound (by norm_num : (0 : ℝ) ≤ (1000 / 999 : ℝ) ^ 2))
    (mul_le_mul_of_nonneg_left massBound (by norm_num : (0 : ℝ) ≤ 160 ^ 2))
  refine graphBound.trans ((mul_le_mul_of_nonneg_left combined (by norm_num)).trans ?_)
  change (33 / 32 : ℝ) * ((1000 / 999) ^ 2 *
    (((257 * 4393 * (51 / 100) ^ 2 + 256 * (51 / 100)) / 255) * force ^ 2) +
      160 ^ 2 * ((51 / 100) * force) ^ 2) ≤ (90 * force) ^ 2
  nlinarith only [sq_nonneg force]

end Cartan.Glue
