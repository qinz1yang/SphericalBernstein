import Mathlib

noncomputable section

open Set Metric NormedSpace

namespace Cartan.CompactSchauderFieldBounds

theorem finiteCompactEllipticity {Index Param Fiber : Type*} [Finite Index]
    [TopologicalSpace Param] [NormedAddCommGroup Fiber] [InnerProductSpace ℝ Fiber]
    [ProperSpace Fiber] {region : Set Param} (compact : IsCompact region)
    (coef : Index → Param → Fiber →L[ℝ] Fiber)
    (regular : ∀ index, ContinuousOn (coef index) region)
    (positive : ∀ index point, point ∈ region → ∀ vec ≠ 0, 0 < inner ℝ (coef index point vec) vec) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ ∀ index point, point ∈ region → ∀ vec,
      lower * ‖vec‖ ^ 2 ≤ inner ℝ (coef index point vec) vec ∧
      inner ℝ (coef index point vec) vec ≤ upper * ‖vec‖ ^ 2 := by
  let samples := region ×ˢ sphere (0 : Fiber) 1
  let energy (index : Index) (sample : Param × Fiber) :=
    inner ℝ (coef index sample.1 sample.2) sample.2
  let values : Set ℝ := ⋃ index, energy index '' samples
  have continuousEnergy (index : Index) : ContinuousOn (energy index) samples := by
    have coefficient : ContinuousOn (fun sample : Param × Fiber => coef index sample.1) samples :=
      (regular index).comp continuous_fst.continuousOn (fun _ member => member.1)
    exact (coefficient.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have compactValues : IsCompact values := isCompact_iUnion fun index =>
    (compact.prod (isCompact_sphere (0 : Fiber) 1)).image_of_continuousOn (continuousEnergy index)
  have positiveValues (value : ℝ) (member : value ∈ values) : 0 < value := by
    obtain ⟨index, sample, inside, rfl⟩ := mem_iUnion.mp member
    exact positive index sample.1 inside.1 sample.2 (ne_zero_of_mem_unit_sphere ⟨_, inside.2⟩)
  obtain ⟨lower, lowerPos, lowerEst⟩ := compactValues.exists_forall_le' continuousOn_id positiveValues
  obtain ⟨upper, upperEst⟩ := compactValues.bddAbove
  refine ⟨lower, max lower upper, lowerPos, le_max_left .., ?_⟩
  intro index point inside vec
  by_cases zero : vec = 0
  · simp [zero]
  have unit : normalize vec ∈ sphere (0 : Fiber) 1 := by
    simpa only [mem_sphere, dist_zero_right] using norm_normalize zero
  have member : energy index (point, normalize vec) ∈ values :=
    mem_iUnion.mpr ⟨index, (point, normalize vec), ⟨inside, unit⟩, rfl⟩
  have scaled : inner ℝ (coef index point vec) vec = energy index (point, normalize vec) * ‖vec‖ ^ 2 := calc
    _ = inner ℝ (coef index point (‖vec‖ • normalize vec)) (‖vec‖ • normalize vec) := by simp only [norm_smul_normalize]
    _ = _ := by simp only [energy, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  rw [scaled]
  exact ⟨mul_le_mul_of_nonneg_right (lowerEst _ member) (sq_nonneg _),
    mul_le_mul_of_nonneg_right ((upperEst member).trans (le_max_right ..)) (sq_nonneg _)⟩

theorem compactFamilyLipschitz {Index Base Target : Type*} [Finite Index]
    [NormedAddCommGroup Base] [NormedSpace ℝ Base] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {region : Set Base} (compact : IsCompact region) (convex : Convex ℝ region)
    (field : Index → Base → Target) (regular : ∀ index, ContDiffOn ℝ 1 (field index) region) :
    ∃ bound : ℝ, 0 ≤ bound ∧ (∀ index point, point ∈ region → ‖field index point‖ ≤ bound) ∧
      ∀ index left, left ∈ region → ∀ right, right ∈ region →
        ‖field index left - field index right‖ ≤ bound * ‖left - right‖ := by
  choose cap capEst using fun index => compact.exists_bound_of_continuousOn (regular index).continuousOn
  choose lip lipEst using fun index => (regular index).exists_lipschitzOnWith one_ne_zero convex compact
  obtain ⟨total, totalEst⟩ := Finite.bddAbove_range (fun index => max (cap index) (lip index : ℝ))
  have common (index : Index) : max (cap index) (lip index : ℝ) ≤ max 0 total :=
    (totalEst (mem_range_self index)).trans (le_max_right ..)
  refine ⟨max 0 total, le_max_left .., fun index point inside =>
    (capEst index point inside).trans ((le_max_left ..).trans (common index)), ?_⟩
  intro index left leftMem right rightMem
  have estimate := lipschitzOnWith_iff_dist_le_mul.mp (lipEst index) left leftMem right rightMem
  rw [dist_eq_norm, dist_eq_norm] at estimate
  exact estimate.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (common index)) (norm_nonneg _))

end Cartan.CompactSchauderFieldBounds
