import Cartan.Lib.PhysicalDivergenceJets

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace Cartan.SchauderCompactEllipticity

open DivergenceJets

theorem uniform_bounds {dim : ℕ} {Base : Type*} [TopologicalSpace Base] {compactSet : Set Base}
    {coeff : Base → Space dim →L[ℝ] Space dim} (compact : IsCompact compactSet)
    (smooth : ContinuousOn coeff compactSet)
    (positive : ∀ point ∈ compactSet, ∀ vector ≠ 0, 0 < ⟪coeff point vector, vector⟫_ℝ) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ ∀ point ∈ compactSet, ∀ vector,
      lower * ‖vector‖ ^ 2 ≤ ⟪coeff point vector, vector⟫_ℝ ∧
      ⟪coeff point vector, vector⟫_ℝ ≤ upper * ‖vector‖ ^ 2 := by
  let domain := compactSet ×ˢ sphere (0 : Space dim) 1
  let test := fun pair : Base × Space dim => ⟪coeff pair.1 pair.2, pair.2⟫_ℝ
  have compactDomain : IsCompact domain := compact.prod (isCompact_sphere ..)
  have cont : ContinuousOn test domain := by
    have cf : ContinuousOn (fun pair : Base × Space dim => coeff pair.1) domain :=
      smooth.comp continuous_fst.continuousOn (fun _ hm => hm.1)
    exact (cf.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have unitBounds : ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∀ pair ∈ domain, lower ≤ test pair ∧ test pair ≤ upper := by
    by_cases inhabited : domain.Nonempty
    · obtain ⟨low, lowMem, minimum⟩ := compactDomain.exists_isMinOn inhabited cont
      obtain ⟨high, highMem, maximum⟩ := compactDomain.exists_isMaxOn inhabited cont
      have unit := mem_sphere_zero_iff_norm.mp lowMem.2
      have ne : low.2 ≠ 0 := by intro eq; simp [eq] at unit
      exact ⟨test low, test high, positive _ lowMem.1 _ ne, minimum highMem,
        fun _ hm => ⟨minimum hm, maximum hm⟩⟩
    · exact ⟨1, 1, one_pos, le_rfl, fun pair hm => (inhabited ⟨pair,hm⟩).elim⟩
  obtain ⟨lower, upper, positiveLower, bounds, units⟩ := unitBounds
  refine ⟨lower, upper, positiveLower, bounds, ?_⟩
  intro point hm vec
  by_cases zero : vec = 0
  · simp [zero]
  let unit := ‖vec‖⁻¹ • vec
  have nz := norm_ne_zero_iff.mpr zero
  have unitNorm : ‖unit‖ = 1 := by simp [unit, norm_smul, nz]
  have est := units (point, unit) ⟨hm, mem_sphere_zero_iff_norm.mpr unitNorm⟩
  have split : ‖vec‖ • unit = vec := by simp [unit, smul_smul, nz]
  have value : ⟪coeff point vec, vec⟫_ℝ = test (point,unit) * ‖vec‖ ^ 2 := by
    calc
      _ = ⟪coeff point (‖vec‖ • unit), ‖vec‖ • unit⟫_ℝ := by rw [split]
      _ = _ := by simp only [test, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [value]
  exact ⟨mul_le_mul_of_nonneg_right est.1 (sq_nonneg _), mul_le_mul_of_nonneg_right est.2 (sq_nonneg _)⟩

end Cartan.SchauderCompactEllipticity
