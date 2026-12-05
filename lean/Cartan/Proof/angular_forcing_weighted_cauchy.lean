import Cartan.Spec.angular_forcing_weighted_cauchy

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Cartan.Proof

namespace AngularForcingWeightedCauchyAux

open Cartan.Round Cartan.Axial

theorem abs_le_amgm (g A B t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 < t) (hg : g ^ 2 ≤ A * B) :
    |g| ≤ (t * A + B / t) / 2 := by
  have hnn : 0 ≤ (t * A + B / t) / 2 := by positivity
  apply abs_le_of_sq_le_sq _ hnn
  have e : ((t * A + B / t) / 2) ^ 2 = A * B + ((t * A - B / t) / 2) ^ 2 := by
    field_simp; ring
  rw [e]; nlinarith [sq_nonneg ((t * A - B / t) / 2)]

/-- Cauchy–Schwarz for integrals from a pointwise product bound; no measurability of `G` needed. -/
theorem sq_integral_le_of_sq_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G A B : α → ℝ} (hA : Integrable A μ) (hB : Integrable B μ)
    (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hB0 : ∀ᵐ x ∂μ, 0 ≤ B x)
    (hG : ∀ᵐ x ∂μ, G x ^ 2 ≤ A x * B x) :
    (∫ x, G x ∂μ) ^ 2 ≤ (∫ x, A x ∂μ) * ∫ x, B x ∂μ := by
  set I := ∫ x, G x ∂μ
  set a := ∫ x, A x ∂μ
  set b := ∫ x, B x ∂μ
  have ha : 0 ≤ a := integral_nonneg_of_ae hA0
  have hb : 0 ≤ b := integral_nonneg_of_ae hB0
  have key : ∀ t : ℝ, 0 < t → |I| ≤ (t * a + b / t) / 2 := by
    intro t ht
    have hint : Integrable (fun x => (t * A x + B x / t) / 2) μ :=
      ((hA.const_mul t).add (hB.div_const t)).div_const 2
    have hae : ∀ᵐ x ∂μ, ‖G x‖ ≤ (t * A x + B x / t) / 2 := by
      filter_upwards [hA0, hB0, hG] with x hAx hBx hGx
      rw [Real.norm_eq_abs]
      exact abs_le_amgm _ _ _ _ hAx hBx ht hGx
    have h := norm_integral_le_of_norm_le hint hae
    rw [Real.norm_eq_abs] at h
    calc |I| ≤ ∫ x, (t * A x + B x / t) / 2 ∂μ := h
      _ = (t * a + b / t) / 2 := by
        rw [integral_div, integral_add (hA.const_mul t) (hB.div_const t), integral_const_mul,
          integral_div]
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hI : I = 0 := by
      by_contra hne
      have hIpos : 0 < |I| := abs_pos.mpr hne
      have h1 := key ((b + 1) / |I|) (by positivity)
      rw [← ha0, mul_zero, zero_add] at h1
      have e : b / ((b + 1) / |I|) / 2 = b * |I| / (2 * (b + 1)) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)] at h1
      nlinarith
    rw [hI, ← ha0]; simp
  · rcases eq_or_lt_of_le (abs_nonneg I) with hI0 | hIpos
    · have hI : I = 0 := abs_eq_zero.mp hI0.symm
      rw [hI]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have h1 := key (|I| / a) (by positivity)
      have e : (|I| / a * a + b / (|I| / a)) / 2 = (|I| + a * b / |I|) / 2 := by
        field_simp
      rw [e] at h1
      have h2 : |I| ≤ a * b / |I| := by linarith
      rw [le_div_iff₀ hIpos] at h2
      rw [← sq_abs]; nlinarith

theorem pointwise_bound (a m F u W lam y : ℝ) (hlam : 0 < lam) (hW0 : 0 ≤ W)
    (hWle : W ≤ 8 * lam * y ^ 3) (hm : m ^ 2 ≤ lam ^ 2) :
    (a * m * F * u * W / lam ^ 2) ^ 2 ≤ (8 * (a ^ 2 / lam * F ^ 2 * y ^ 3)) * (W * u ^ 2) := by
  have key : m ^ 2 * W ^ 2 ≤ 8 * y ^ 3 * W * lam ^ 3 := by
    calc m ^ 2 * W ^ 2 ≤ lam ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg W)
      _ = lam ^ 2 * W * W := by ring
      _ ≤ lam ^ 2 * W * (8 * lam * y ^ 3) := mul_le_mul_of_nonneg_left hWle (by positivity)
      _ = 8 * y ^ 3 * W * lam ^ 3 := by ring
  have e1 : (a * m * F * u * W / lam ^ 2) ^ 2 = (a * F * u) ^ 2 * (m ^ 2 * W ^ 2) / lam ^ 4 := by
    field_simp
  have e2 : (8 * (a ^ 2 / lam * F ^ 2 * y ^ 3)) * (W * u ^ 2) =
      (a * F * u) ^ 2 * (8 * y ^ 3 * W * lam ^ 3) / lam ^ 4 := by
    field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left key (sq_nonneg _)

theorem inner_split (p q : Space 7) :
    ⟪p, q⟫_ℝ = ⟪horizontal p, horizontal q⟫_ℝ + axial p * axial q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, horizontal, axial]
  rw [Fin.sum_univ_castSucc]
  ring

theorem norm_sq_split (p : Space 7) : ‖p‖ ^ 2 = ‖horizontal p‖ ^ 2 + axial p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_split]; ring

theorem sliceProjection_sq_le (normal : Space 7 → Space 7) (point : Space 7) :
    ‖sliceProjection normal point‖ ^ 2 ≤ ‖horizontal (normal point)‖ ^ 2 := by
  unfold sliceProjection angleAt
  set v := horizontal (normal point)
  set h := horizontal point
  have hθ : ‖‖h‖⁻¹ • h‖ ^ 2 ≤ 1 := by
    rcases eq_or_ne ‖h‖ 0 with h0 | h0
    · rw [h0]; simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]; simp
  set θ := ‖h‖⁻¹ • h
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rw [← real_inner_self_eq_norm_sq] at hθ
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm θ v, RCLike.conj_to_real]
  nlinarith [sq_nonneg ⟪v, θ⟫_ℝ, real_inner_self_nonneg (x := θ)]

theorem measurableSet_interior (surface : Set (Cartan.Sphere 6)) (hc : IsCompact surface) :
    MeasurableSet (Cartan.Axial.interior surface) := by
  have hcont : Continuous fun p : Cartan.Sphere 6 => axial p.val := by
    unfold axial
    exact (EuclideanSpace.proj (Fin.last 6) : Space 7 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have : Cartan.Axial.interior surface = surface ∩ (fun p : Cartan.Sphere 6 => axial p.val) ⁻¹' Ioo 0 1 := rfl
  rw [this]
  exact hc.isClosed.measurableSet.inter (isOpen_Ioo.preimage hcont).measurableSet

theorem interior_facts (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ y b : ℝ, y ∈ Set.Icc 0 1 → y ^ 2 + b ^ 2 ≤ 1 →
      compactWeight d y b ≤ 8 * normalLength d b * y ^ 3)
    (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) (hrefl : Reflected surface normal)
    (p : Cartan.Sphere 6) (hp : p ∈ Cartan.Axial.interior surface) :
    0 < normalLength d (axial (normal p.val)) ∧
      0 ≤ compactWeight d (axial p.val) (axial (normal p.val)) ∧
      compactWeight d (axial p.val) (axial (normal p.val)) ≤
        8 * normalLength d (axial (normal p.val)) * axial p.val ^ 3 ∧
      ‖sliceProjection normal p.val‖ ^ 2 ≤ normalLength d (axial (normal p.val)) ^ 2 ∧
      0 < axial p.val := by
  obtain ⟨hps, hy0, hy1⟩ := hp
  have hin : p.val ∈ inSpace surface := ⟨p, hps, rfl⟩
  obtain ⟨patch, hAt⟩ := hrefl.1 p.val hin
  obtain ⟨hNn, hNp, -⟩ := hrefl.2.1.2 p.val patch hAt
  rw [hAt.1] at hNp
  have hpn : ‖p.val‖ = 1 := by simp
  have hslice := sliceProjection_sq_le normal p.val
  set N := normal p.val with hNdef
  set y := axial p.val with hydef
  set b := axial N with hbdef
  have hsplitp := norm_sq_split p.val
  have hsplitN := norm_sq_split N
  have hinner := inner_split p.val N
  rw [hpn] at hsplitp
  rw [hNn] at hsplitN
  rw [hNp] at hinner
  have hyb : y ^ 2 + b ^ 2 ≤ 1 := by
    have h1 : ⟪horizontal p.val, horizontal N⟫_ℝ = -(y * b) := by linarith
    have h2 := abs_real_inner_le_norm (horizontal p.val) (horizontal N)
    rw [h1, abs_neg] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, mul_pow] at h3
    have e1 : ‖horizontal p.val‖ ^ 2 = 1 - y ^ 2 := by linarith
    have e2 : ‖horizontal N‖ ^ 2 = 1 - b ^ 2 := by linarith
    rw [e1, e2] at h3
    nlinarith
  have hq : 1 - b ^ 2 ≤ 1 - (1 - d) * b ^ 2 := by nlinarith [hd.1, sq_nonneg b]
  have hqpos : 0 < 1 - (1 - d) * b ^ 2 := by nlinarith
  have hlam : 0 < normalLength d b := Real.sqrt_pos.mpr hqpos
  have hlam2 : normalLength d b ^ 2 = 1 - (1 - d) * b ^ 2 := Real.sq_sqrt hqpos.le
  refine ⟨hlam, ?_, hW y b ⟨hy0.le, hy1.le⟩ hyb, ?_, hy0⟩
  · dsimp only [compactWeight]
    apply mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    split_ifs
    · exact (Real.exp_pos _).le
    · apply Real.rpow_nonneg
      have h1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1.le
      have h2 : 1 ≤ y⁻¹ ^ 2 := one_le_pow₀ h1
      have h3 := mul_nonneg hd.1 (sub_nonneg.mpr h2)
      linarith
  · rw [hlam2]
    have e2 : ‖horizontal N‖ ^ 2 = 1 - b ^ 2 := by linarith
    linarith

end AngularForcingWeightedCauchyAux

end Cartan.Proof

namespace Cartan.Proof

open Cartan.Round Cartan.Axial AngularForcingWeightedCauchyAux

theorem angular_forcing_weighted_cauchy : Cartan.Spec.angular_forcing_weighted_cauchy := by
  intro d hd hW surface normal hcompact hrefl hP speed hM
  have hS := measurableSet_interior surface hcompact
  have hfacts := interior_facts d hd hW surface normal hrefl
  show (-∫ point in Cartan.Axial.interior surface,
      (let component := axial (normal point.val)
       ‖horizontal point.val‖ * ‖sliceProjection normal point.val‖ *
         force d surface normal point.val * speed point.val *
         compactWeight d (axial point.val) component / normalLength d component ^ 2) ∂μH[5]) ^ 2 ≤
    (8 * ∫ point in Cartan.Axial.interior surface, forcingBudgetDensity d surface normal point ∂μH[5]) *
      ∫ point in Cartan.Axial.interior surface, testMassDensity d normal speed point ∂μH[5]
  rw [neg_sq]
  refine (sq_integral_le_of_sq_le_mul (hP.const_mul 8) hM ?_ ?_ ?_).trans_eq ?_
  · refine ae_restrict_of_forall_mem hS fun p hp => ?_
    obtain ⟨hlam, -, -, -, hy⟩ := hfacts p hp
    dsimp only [forcingBudgetDensity]
    have := pow_nonneg hy.le 3
    positivity
  · refine ae_restrict_of_forall_mem hS fun p hp => ?_
    obtain ⟨-, hW0, -, -, -⟩ := hfacts p hp
    dsimp only [testMassDensity]
    positivity
  · refine ae_restrict_of_forall_mem hS fun p hp => ?_
    obtain ⟨hlam, hW0, hWle, hm, -⟩ := hfacts p hp
    exact pointwise_bound _ _ _ _ _ _ _ hlam hW0 hWle hm
  · rw [integral_const_mul]
    rfl

end Cartan.Proof
