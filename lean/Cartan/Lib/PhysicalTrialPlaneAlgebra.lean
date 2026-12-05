import Cartan.Lib.PhysicalChamberForms

noncomputable section

open Matrix Set

namespace Cartan.PhysicalTrialPlaneAlgebra

abbrev alpha (shifted : Bool) : ℝ := if shifted then 255/257 else 63/65
abbrev shift (shifted : Bool) : ℝ := if shifted then -2 else 0

theorem inverseMetric_symm (dim : ℕ) (center : PhysicalCenter) (beta label : ℝ) :
    (PhysicalChamberForms.geometry dim center beta label).metric⁻¹.IsSymm := by
  apply Matrix.IsSymm.inv
  ext first second
  exact real_inner_comm (derivAxis first (physicalPoint center) beta label)
    (derivAxis second (physicalPoint center) beta label)

theorem trialGram_symm (dim : ℕ) (center : PhysicalCenter) (coeff offset : ℝ) :
    (physicalTrialGram dim center coeff offset).IsSymm := by
  ext first second
  unfold physicalTrialGram
  simp only [transpose_apply, of_apply]
  congr 1
  funext beta label
  rw [(inverseMetric_symm dim center beta label).dotProduct_mulVec_comm]
  ring

theorem certified_margin {dim : ℕ} {center : PhysicalCenter} (trials : physicalTrials dim center)
    (shifted : Bool) :
    let gram := physicalTrialGram dim center (alpha shifted) (shift shifted)
    gram 0 0 + 5 * |gram 1 0| < -6 ∧ 5 * gram 1 1 + |gram 1 0| < -6 := by
  have hfirst := trials shifted 0
  have hcross := trials shifted 1
  have hlast := trials shifted 2
  dsimp only
  by_cases four : dim = 4 <;> cases shifted <;>
    simp [trialRange, four, Matrix.cons_val_one, Matrix.cons_val_zero,
      alpha, shift] at hfirst hcross hlast ⊢ <;>
    (rcases hfirst with ⟨_, hfirst⟩; rcases hcross with ⟨hlower, hupper⟩;
     rcases hlast with ⟨_, hlast⟩; rw [abs, max_def]; split <;> constructor <;> linarith)

theorem strict_quadratic {first cross last : ℝ} (hfirst : first + 5 * |cross| < 0)
    (hlast : 5 * last + |cross| < 0) {left right : ℝ} (hne : left ≠ 0 ∨ right ≠ 0) :
    first * left ^ 2 + 2 * cross * left * right + last * right ^ 2 < 0 := by
  have hcross : 2 * cross * left * right ≤ 2 * |cross| * |left| * |right| := by
    simpa [abs_mul, mul_assoc] using le_abs_self (2 * cross * left * right)
  have hyoung := mul_nonneg (abs_nonneg cross) (sq_nonneg (5 * |left| - |right|))
  rw [sub_sq, mul_pow, sq_abs, sq_abs] at hyoung
  have hleft := mul_nonpos_of_nonpos_of_nonneg hfirst.le (sq_nonneg left)
  have hright := mul_nonpos_of_nonpos_of_nonneg hlast.le (sq_nonneg right)
  rcases hne with hne | hne
  · have hlt := mul_neg_of_neg_of_pos hfirst (sq_pos_of_ne_zero hne)
    nlinarith only [hcross, hyoung, hlt, hright]
  · have hlt := mul_neg_of_neg_of_pos hlast (sq_pos_of_ne_zero hne)
    nlinarith only [hcross, hyoung, hlt, hleft]

theorem negativePlane_of_coefficients {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (value : Space → ℝ) (map : (Fin 2 → ℝ) →ₗ[ℝ] Space) (zero : value 0 = 0)
    (neg : ∀ coeff, coeff ≠ 0 → value (map coeff) < 0) : Spectral.HasNegativePlane value 2 := by
  have inj : Function.Injective map := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro coeff hc
    by_contra hne
    have hn := neg coeff hne
    rw [LinearMap.mem_ker.mp hc, zero] at hn
    exact lt_irrefl _ hn
  let equiv := LinearEquiv.ofInjective map inj
  exact ⟨LinearMap.range map, Module.Finite.range map, by simpa using equiv.finrank_eq.symm,
    fun vector ⟨coeff, hcoeff⟩ hv => hcoeff ▸ neg coeff (fun h => hv (by simp [← hcoeff, h]))⟩

theorem plane_of_approximate_entries {dim : ℕ} {center : PhysicalCenter}
    (trials : physicalTrials dim center) (shifted : Bool)
    {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (value : Space → ℝ) (map : (Fin 2 → ℝ) →ₗ[ℝ] Space) (first cross last : ℝ)
    (representation : ∀ coeff, value (map coeff) =
      first * coeff 0 ^ 2 + 2 * cross * coeff 0 * coeff 1 + last * coeff 1 ^ 2)
    (close : let gram := physicalTrialGram dim center (alpha shifted) (shift shifted)
      |first - gram 0 0| < 1 ∧ |cross - gram 1 0| < 1 ∧ |last - gram 1 1| < 1) :
    Spectral.HasNegativePlane value 2 := by
  obtain ⟨hf, hc, hl⟩ := close
  obtain ⟨hf', hl'⟩ := certified_margin trials shifted
  have hcross := abs_sub_abs_le_abs_sub cross
    (physicalTrialGram dim center (alpha shifted) (shift shifted) 1 0)
  apply negativePlane_of_coefficients value map
  · simpa using representation 0
  intro coeff hne
  rw [representation]
  apply strict_quadratic (by linarith [(abs_lt.mp hf).2]) (by linarith [(abs_lt.mp hl).2])
  by_contra! h
  exact hne (by ext slot; fin_cases slot <;> simp [h.1, h.2])

end Cartan.PhysicalTrialPlaneAlgebra
