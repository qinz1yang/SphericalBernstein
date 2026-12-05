import Cartan.Spec.cartan_cylinder_shifted_coefficient_control
import Cartan.Spec.cartan_clamped_basis_interior_c2
import Cartan.Spec.cartan_moving_source_chart_interior_c2
import Cartan.Spec.cartan_inverse_branch_source_beta_c2
import Cartan.Spec.cartan_cylinder_fixed_jet_continuity
import Cartan.Spec.cartan_cylinder_minus_unamplified_bound
import Cartan.Spec.cartan_cylinder_shift_energy_difference_bound

namespace Cartan.Glue

private theorem coefficient_window_geo {low high param : ℝ}
    (window : Cartan.spectralCase low high) (within : param ∈ Set.Icc low high) :
    Cartan.geoParams param := by
  rcases window with ⟨index, rfl, rfl⟩ | ⟨dim, evenDim, dimLower, _, lowEq, highEq⟩
  · have indexBound : (index.val : ℝ) < 128 := by exact_mod_cast index.isLt
    exact Or.inl ⟨le_trans (by positivity) within.1, by linarith [within.2]⟩
  · subst high
    rw [le_antisymm within.2 within.1, lowEq]
    by_cases eight : dim = 8
    · exact Or.inr (by norm_num [eight])
    · have ten : 10 ≤ dim := by
        obtain ⟨half, halfEq⟩ := evenDim
        omega
      have tenReal : (10 : ℝ) ≤ dim := by exact_mod_cast ten
      have denom : 0 < (dim : ℝ) - 1 := by linarith
      exact Or.inl ⟨by positivity, (div_le_iff₀ denom).2 (by linarith)⟩

theorem cartan_cylinder_shifted_coefficient_control :
    Cartan.Spec.cartan_clamped_basis_interior_c2 →
    Cartan.Spec.cartan_moving_source_chart_interior_c2 →
    Cartan.Spec.cartan_inverse_branch_source_beta_c2 →
    Cartan.Spec.cartan_cylinder_fixed_jet_continuity →
    Cartan.Spec.cartan_cylinder_minus_unamplified_bound →
    Cartan.Spec.cartan_cylinder_shift_energy_difference_bound →
    Cartan.Spec.cartan_cylinder_shifted_coefficient_control := by
  intro basis source inverse fixedJet minusEstimate shiftEstimate
  intro moving _ chart low high window param within certified
  obtain ⟨branch, bounds⟩ := certified
  have geo := coefficient_window_geo window within
  have nonneg : 0 ≤ param := by
    rcases geo with interval | rfl
    · exact interval.1
    · norm_num
  obtain ⟨targetReg, pointReg⟩ := source moving param chart geo (basis 512 (by decide))
  obtain ⟨angleRange, angleReg⟩ := inverse moving param branch targetReg
  have continuousJets := fixedJet moving param nonneg bounds pointReg angleRange angleReg
  have minusBound := minusEstimate moving param nonneg bounds
  refine ⟨⟨continuousJets _, 12288, by norm_num, minusBound⟩,
    ⟨continuousJets _, 13824, by norm_num, ?_⟩⟩
  intro logq label hlabel velocity value
  let plus := (Cartan.shiftedForm moving param (1/256) logq label).eval velocity value
  let minus := (Cartan.shiftedForm moving param (-1/256) logq label).eval velocity value
  have triangle : |plus| ≤ |plus - minus| + |minus| := by
    simpa only [sub_zero] using abs_sub_le plus minus 0
  change |plus| ≤ _
  have changeBound := shiftEstimate moving param bounds logq label hlabel velocity value
  change |plus - minus| ≤ _ at changeBound
  have baseBound := minusBound logq label hlabel velocity value
  change |minus| ≤ _ at baseBound
  linarith only [triangle, changeBound, baseBound]

end Cartan.Glue
