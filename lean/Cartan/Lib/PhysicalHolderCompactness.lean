import Cartan.Lib.PhysicalHolderInclusionBounds

noncomputable section

namespace Cartan.PhysicalHolderCompactness

open Metric Set Function PhysicalHolderJetBounds PhysicalHolderInclusionBounds

def supportedUnitLipschitz {dim : ℕ} (domain : Set (Vec (dim + 6))) : Set (Ambient dim 0) :=
  {v | support (valueMap v) ⊆ domain ∧ (∀ p, ‖valueMap v p‖ ≤ 1) ∧ LipschitzWith 1 (valueMap v)}

theorem totallyBounded_supportedUnitLipschitz {dim : ℕ} {domain : Set (Vec (dim + 6))}
    (compact : IsCompact domain) : TotallyBounded (supportedUnitLipschitz domain) := by
  classical
  apply totallyBounded_of_finite_discretization
  intro epsilon pos
  obtain ⟨delta, dpos, small⟩ := small_sup_small_norm (dim := dim) pos
  have quarter : 0 < delta / 4 := by positivity
  obtain ⟨points, _, finitePoints, nearPoints⟩ := finite_cover_balls_of_compact compact quarter
  obtain ⟨levels, _, finiteLevels, nearLevels⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℝ) 1) quarter
  let _ := finitePoints.fintype
  let _ := finiteLevels.fintype
  let family := supportedUnitLipschitz domain
  have level (v : family) (p : points) : ∃ q : levels, dist (valueMap v.val p) q < delta / 4 := by
    have member : valueMap v.val p ∈ closedBall (0 : ℝ) 1 := by
      simpa only [mem_closedBall, dist_zero_right] using v.property.2.1 p
    obtain ⟨q, hq, distance⟩ := mem_iUnion₂.mp (nearLevels member)
    exact ⟨⟨q, hq⟩, distance⟩
  choose digit close using level
  refine ⟨points → levels, inferInstance, digit, ?_⟩
  intro v w same
  have sup (p) : ‖valueMap (v.val - w.val) p‖ ≤ delta := by
    change dist (valueMap v.val p) (valueMap w.val p) ≤ delta
    by_cases inside : p ∈ domain
    · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (nearPoints inside)
      have left := v.property.2.2.dist_le_mul p x
      have right := w.property.2.2.dist_le_mul p x
      simp only [NNReal.coe_one, one_mul] at left right
      have common : digit v ⟨x, hx⟩ = digit w ⟨x, hx⟩ := congrFun same ⟨x, hx⟩
      have vclose := close v ⟨x, hx⟩
      have wclose := close w ⟨x, hx⟩
      rw [← common] at wclose
      have middle := dist_triangle_right (valueMap v.val x) (valueMap w.val x) (digit v ⟨x, hx⟩ : ℝ)
      have whole := dist_triangle4_right (valueMap v.val p) (valueMap w.val p) (valueMap v.val x) (valueMap w.val x)
      change dist p x < delta / 4 at hpx
      change dist (valueMap v.val x) _ < delta / 4 at vclose
      change dist (valueMap w.val x) _ < delta / 4 at wclose
      linarith
    · have vz : valueMap v.val p = 0 := notMem_support.mp (fun h => inside (v.property.1 h))
      have wz : valueMap w.val p = 0 := notMem_support.mp (fun h => inside (w.property.1 h))
      simpa only [vz, wz, dist_self] using dpos.le
  have lip : LipschitzWith 2 (valueMap (v.val - w.val)) := by
    rw [map_sub]
    have subLip := v.property.2.2.sub w.property.2.2
    rw [one_add_one_eq_two] at subLip
    exact subLip
  rw [dist_eq_norm]
  exact small _ sup lip

end Cartan.PhysicalHolderCompactness
