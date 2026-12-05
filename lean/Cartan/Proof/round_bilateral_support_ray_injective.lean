import Cartan.Spec.round_bilateral_support_ray_injective

namespace Cartan.Proof

private theorem supportRay_angle {height : ℝ}
    (strip : |height| < Real.arctan (1 / 49)) :
    height ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      49 * |Real.sin height| < Real.cos height := by
  have radius := Real.arctan_lt_pi_div_two (1 / 49)
  have angle := abs_lt.mp (strip.trans radius)
  have cosine := Real.cos_pos_of_mem_Ioo angle
  have upper := Real.tan_lt_tan_of_lt_of_lt_pi_div_two angle.1 radius (abs_lt.mp strip).2
  have lower := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
    (by linarith : -(Real.pi / 2) < -Real.arctan (1 / 49)) angle.2 (abs_lt.mp strip).1
  rw [Real.tan_arctan] at upper
  rw [Real.tan_neg, Real.tan_arctan] at lower
  have tangent : |Real.tan height| < 1 / 49 := abs_lt.mpr ⟨lower, upper⟩
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos cosine, div_lt_iff₀ cosine] at tangent
  exact ⟨angle, by linarith⟩

theorem round_bilateral_support_ray_injective : Cartan.Spec.round_bilateral_support_ray_injective := by
  intro dim base normal injective frame support
  have unitBase (source : Sphere (dim + 4)) : ‖(base source).val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (base source).property
  have strictPairing (first second : Sphere (dim + 4)) (height : ℝ)
      (strip : |height| < Real.arctan (1 / 49)) (distinct : first ≠ second) :
      inner ℝ (PhysicalSignedTube.rayMap base normal (first, height)) (base second).val <
        inner ℝ (PhysicalSignedTube.rayMap base normal (first, height)) (base first).val := by
    let point := (base first).val
    let other := (base second).val
    have chordPositive : 0 < ‖other - point‖ ^ 2 := by
      have unequal : other ≠ point := fun equal => distinct (injective (Subtype.ext equal.symm))
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr unequal))
    have chordIdentity :
        2 * inner ℝ point (other - point) = -‖other - point‖ ^ 2 := by
      have normIdentity := norm_sub_sq_real point other
      rw [norm_sub_rev point other, unitBase first, unitBase second] at normIdentity
      rw [inner_sub_right, real_inner_self_eq_norm_sq, unitBase first]
      linarith
    have bound : 2 * |inner ℝ (normal point) (other - point)| ≤ 49 * ‖other - point‖ ^ 2 :=
      support first second
    have normalTerm :
        2 * (Real.sin height * inner ℝ (normal point) (other - point)) ≤
          49 * |Real.sin height| * ‖other - point‖ ^ 2 := by
      calc
        _ ≤ 2 * |Real.sin height * inner ℝ (normal point) (other - point)| := by
          gcongr
          exact le_abs_self _
        _ = |Real.sin height| * (2 * |inner ℝ (normal point) (other - point)|) := by
          rw [abs_mul]
          ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left bound (abs_nonneg (Real.sin height)) using 1
          ring
    have coefficient := mul_lt_mul_of_pos_right (supportRay_angle strip).2 chordPositive
    have radialTerm := congrArg (fun value : ℝ => Real.cos height * value) chordIdentity
    have pairing : inner ℝ (PhysicalSignedTube.rayMap base normal (first, height))
        (other - point) < 0 := by
      change inner ℝ (Real.cos height • point + Real.sin height • normal point) (other - point) < 0
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith only [radialTerm, normalTerm, coefficient]
    rwa [inner_sub_right, sub_neg] at pairing
  rintro ⟨first, height⟩ firstStrip ⟨second, time⟩ secondStrip equalRays
  have heightStrip : |height| < Real.arctan (1 / 49) := firstStrip
  have timeStrip : |time| < Real.arctan (1 / 49) := secondStrip
  have equalFeet : first = second := by
    by_contra distinct
    have forward := strictPairing first second height heightStrip distinct
    have backward := strictPairing second first time timeStrip (Ne.symm distinct)
    rw [← equalRays] at backward
    exact (lt_asymm forward backward)
  subst second
  let point := (base first).val
  have onBase : point ∈ Round.inSpace (Set.range base) :=
    ⟨base first, ⟨first, rfl⟩, rfl⟩
  obtain ⟨normalUnit, orthogonal⟩ := frame point onBase
  have readHeight (parameter : ℝ) :
      inner ℝ (PhysicalSignedTube.rayMap base normal (first, parameter)) (normal point) =
        Real.sin parameter := by
    change inner ℝ (Real.cos parameter • point + Real.sin parameter • normal point)
      (normal point) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, orthogonal,
      real_inner_self_eq_norm_sq, normalUnit]
    ring
  have equalSines : Real.sin height = Real.sin time :=
    (readHeight height).symm.trans ((congrArg (fun value => inner ℝ value (normal point))
      equalRays).trans (readHeight time))
  have equalTimes := Real.strictMonoOn_sin.injOn
    (Set.Ioo_subset_Icc_self (supportRay_angle heightStrip).1)
    (Set.Ioo_subset_Icc_self (supportRay_angle timeStrip).1) equalSines
  exact Prod.ext rfl equalTimes

end Cartan.Proof
