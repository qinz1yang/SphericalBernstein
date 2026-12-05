import Cartan.Proof.hilbert_polynomial_cosine_sampling
import Cartan.Proof.squared_integral_sampling_and_ellipse_error

noncomputable section

open Set Cartan.AxialSampling
open scoped Real

namespace Cartan.QuarterLobattoTransfer

def angle (count : ℕ) (index : Fin (count + 1)) : ℝ := index.val * π / count

def angles (count : ℕ) : Finset ℝ := Finset.univ.image (angle count)

theorem mesh {count : ℕ} (positive : 0 < count) : angleNet (angles count) (π / (2 * count)) := by
  have pos : 0 < (count : ℝ) := by exact_mod_cast positive
  refine ⟨by positivity, ?_, ?_⟩
  · intro theta member
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp member
    have index_le : (index.val : ℝ) ≤ count := by exact_mod_cast Nat.le_of_lt_succ index.isLt
    exact ⟨by unfold angle; positivity, (div_le_iff₀ pos).2 (by nlinarith [Real.pi_pos])⟩
  · rintro theta ⟨lower, upper⟩
    let scaled := theta * count / π
    have nonneg : 0 ≤ scaled := by dsimp [scaled]; positivity
    have capped : scaled ≤ count := (div_le_iff₀ Real.pi_pos).2 (by nlinarith)
    have near := abs_le.mp (abs_sub_round scaled)
    have rounded_nonneg : 0 ≤ round scaled := by
      have bound : (-1 : ℝ) < (round scaled : ℝ) := by linarith [near.2]
      have : (-1 : ℤ) < round scaled := by exact_mod_cast bound
      omega
    have rounded_le : round scaled ≤ (count : ℤ) := by
      have limit : (round scaled : ℝ) < (count : ℝ) + 1 := by linarith [near.1]
      exact Int.le_of_lt_add_one (by exact_mod_cast limit)
    let index : Fin (count + 1) := ⟨(round scaled).toNat, by omega⟩
    refine ⟨angle count index, Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩, ?_⟩
    have cast_index : (index.val : ℝ) = round scaled := by
      exact_mod_cast Int.toNat_of_nonneg rounded_nonneg
    have eqn : theta - angle count index = (scaled - (round scaled : ℝ)) * (π / count) := by
      unfold angle
      rw [cast_index]
      dsimp [scaled]
      field_simp
    rw [eqn, abs_mul, abs_of_pos (div_pos Real.pi_pos pos)]
    calc
      _ ≤ (1 / 2 : ℝ) * (π / count) := by gcongr; exact abs_sub_round scaled
      _ = _ := by ring

theorem transfer {realSpace complexSpace : Type} [NormedAddCommGroup realSpace]
    [InnerProductSpace ℝ realSpace] [CompleteSpace realSpace] [NormedAddCommGroup complexSpace]
    [NormedSpace ℂ complexSpace] [CompleteSpace complexSpace] [NormedSpace ℝ complexSpace]
    [IsScalarTower ℝ ℂ complexSpace] (projection : complexSpace →L[ℝ] realSpace)
    (extension : ℂ → complexSpace) {count degree : ℕ} {radius bound sample : ℝ}
    (positive : 0 < count) (degree_lt : degree < count) (contract : ‖projection‖ ≤ 1)
    (ellipse : ellipseBound extension radius bound)
    (samples : ∀ index, ‖projection (extension (Real.cos (angle count index) : ℝ))‖ ≤ sample)
    {point : ℝ} (member : point ∈ Icc (-1 : ℝ) 1) :
    ‖projection (extension (point : ℂ))‖ ≤
      (sample + 2 * bound / (radius ^ degree * (radius - 1))) /
        Real.cos (degree * (π / (2 * count))) + 2 * bound / (radius ^ degree * (radius - 1)) := by
  obtain ⟨coeff, approx⟩ := (Proof.squared_integral_sampling_and_ellipse_error
    Proof.hilbert_polynomial_cosine_sampling).2 realSpace complexSpace projection extension degree radius
      bound contract ellipse
  let err := 2 * bound / (radius ^ degree * (radius - 1))
  have node_bound : ∀ theta ∈ angles count, ‖polynomial coeff (Real.cos theta)‖ ≤ sample + err := by
    intro theta ht
    obtain ⟨index, _, rfl⟩ := Finset.mem_image.mp ht
    let theta := angle count index
    have hc : Real.cos theta ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have ha := approx _ hc
    calc
      _ ≤ ‖projection (extension (Real.cos theta : ℝ))‖ +
          ‖projection (extension (Real.cos theta : ℝ)) - polynomial coeff (Real.cos theta)‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (projection (extension (Real.cos theta : ℝ)))
          (projection (extension (Real.cos theta : ℝ)) - polynomial coeff (Real.cos theta))
      _ ≤ _ := add_le_add (samples index) ha
  have hc : 0 < (count : ℝ) := by exact_mod_cast positive
  have hd : (degree : ℝ) < count := by exact_mod_cast degree_lt
  have small : (degree : ℝ) * (π / (2 * count)) < π / 2 := by
    field_simp
    nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr hd) Real.pi_pos]
  have sampled := Proof.hilbert_polynomial_cosine_sampling realSpace degree coeff (angles count)
    (π / (2 * count)) (sample + err) (mesh positive) small node_bound point member
  have triangle := norm_sub_le (polynomial coeff point)
    (polynomial coeff point - projection (extension (point : ℂ)))
  rw [sub_sub_cancel, norm_sub_rev] at triangle
  exact triangle.trans (add_le_add sampled (approx point member))

def energyRoot : ℝ := 3273058186385511636365586655323972146652217628937964763 / 2 ^ 240

theorem cosine_lower : 2 / 7 < Real.cos (104 * (π / (2 * 128))) := by
  rw [show 104 * (π / (2 * 128)) = π / 2 - 3 * π / 32 by ring, Real.cos_pi_div_two_sub]
  have small : 3 * π / 32 < (3 / 10 : ℝ) := by linarith [Real.pi_lt_d2]
  have cube := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * π / 32) small.le 3
  linarith [Real.sin_gt_sub_cube (show 0 < 3 * π / 32 by positivity), Real.pi_gt_d2]

theorem energy_margin {scale : ℝ} (nonneg : 0 ≤ scale) :
    (12 * energyRoot * scale + 2 * (2 ^ 227 * scale) / ((8 : ℝ) ^ 104 * (8 - 1))) /
      Real.cos (104 * (π / (2 * 128))) + 2 * (2 ^ 227 * scale) / ((8 : ℝ) ^ 104 * (8 - 1)) ≤
        (351 / 1000 / 2 ^ 52) * scale := by
  have num : 0 ≤ 12 * energyRoot * scale + 2 * (2 ^ 227 * scale) / ((8 : ℝ) ^ 104 * (8 - 1)) := by
    unfold energyRoot
    positivity
  apply le_trans (add_le_add (div_le_div_of_nonneg_left num (by norm_num : (0 : ℝ) < 2/7)
    cosine_lower.le) (le_refl _))
  unfold energyRoot
  norm_num1
  linarith

end Cartan.QuarterLobattoTransfer
