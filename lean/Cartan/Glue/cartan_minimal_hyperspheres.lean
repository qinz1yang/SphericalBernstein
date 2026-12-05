import Cartan.Spec.cartan_minimal_hyperspheres
import Cartan.Spec.cartan_two_physical_normal_graphs
import Cartan.Spec.cartan_moving_forcing_from_nodes
import Cartan.Spec.cartan_moving_window_signed_index
import Cartan.Spec.cartan_moving_buffered_tube_and_estimates
import Cartan.Spec.cartan_folded_smooth_centers_and_prescription
import Cartan.Spec.cartan_moving_sharp_compact_continuation
import Cartan.Spec.round_hypersurface_stationarity_and_jacobi
import Cartan.Spec.cartan_signed_variation_excludes_equator

namespace Cartan.Glue

private theorem forcingParameter (dim : ℕ) (evenDim : Even dim) (lower : 8 ≤ dim) :
    let param := 3 / ((dim : ℝ) - 1)
    param ∈ Set.Icc (0 : ℝ) (1/4) ∨ param ∈ ({3/7,1/3,3/11} : Set ℝ) := by
  by_cases large : 14 ≤ dim
  · have bound : (14 : ℝ) ≤ dim := by exact_mod_cast large
    have positive : 0 < (dim : ℝ) - 1 := by linarith
    exact Or.inl ⟨by positivity, (div_le_iff₀ positive).2 (by linarith)⟩
  · obtain ⟨half, parity⟩ := evenDim
    have cases : dim = 8 ∨ dim = 10 ∨ dim = 12 := by omega
    rcases cases with rfl | rfl | rfl <;> right <;> norm_num

private theorem spectralWindow (dim : ℕ) (evenDim : Even dim) (lower : 8 ≤ dim) :
    ∃ low high : ℝ, spectralCase low high ∧ 3 / ((dim : ℝ) - 1) ∈ Set.Icc low high := by
  let param := 3 / ((dim : ℝ) - 1)
  by_cases singleton : dim ≤ 384
  · exact ⟨param, param, Or.inr ⟨dim, evenDim, lower, singleton, rfl, rfl⟩, le_rfl, le_rfl⟩
  · obtain ⟨half, parity⟩ := evenDim
    have large : 386 ≤ dim := by omega
    have bound : (386 : ℝ) ≤ dim := by exact_mod_cast large
    have positive : 0 < (dim : ℝ) - 1 := by linarith
    have scaled : 0 ≤ param * 16384 := by dsimp [param]; positivity
    have upper : param * 16384 < 128 := by
      dsimp [param]
      rw [div_mul_eq_mul_div, div_lt_iff₀ positive]
      linarith
    let index : Fin 128 := ⟨⌊param * 16384⌋₊, (Nat.floor_lt scaled).2 (by simpa using upper)⟩
    refine ⟨index.val / (16384 : ℝ), (index.val + 1 : ℝ) / 16384, Or.inl ⟨index, rfl, rfl⟩, ?_, ?_⟩
    · exact (div_le_iff₀ (by norm_num)).2 (Nat.floor_le scaled)
    · exact (le_div_iff₀ (by norm_num)).2 (Nat.lt_floor_add_one (param * 16384)).le

theorem cartan_minimal_hyperspheres :
    Cartan.Spec.cartan_two_physical_normal_graphs →
    Cartan.Spec.cartan_moving_forcing_from_nodes →
    Cartan.Spec.cartan_moving_window_signed_index →
    Cartan.Spec.cartan_moving_buffered_tube_and_estimates →
    Cartan.Spec.cartan_folded_smooth_centers_and_prescription →
    Cartan.Spec.cartan_moving_sharp_compact_continuation →
    Cartan.Spec.round_hypersurface_stationarity_and_jacobi →
    Cartan.Spec.cartan_signed_variation_excludes_equator →
    Cartan.Spec.cartan_minimal_hyperspheres := by
  intro small forcing spectral geometry smooth continuation round exclude moving four six sites angle quarter physical
    integral derivative chart cylinder ends branch tails matrices fourChecks sixChecks dim evenDim lower
  by_cases fourDim : dim = 4
  · subst dim
    exact small 4 four (Or.inl rfl) fourChecks
  by_cases sixDim : dim = 6
  · subst dim
    exact small 6 six (Or.inr rfl) sixChecks
  have movingDim : 8 ≤ dim := by obtain ⟨half, parity⟩ := evenDim; omega
  let param := 3 / ((dim : ℝ) - 1)
  have covered := forcingParameter dim evenDim movingDim
  obtain ⟨low, high, window, member⟩ := spectralWindow dim evenDim movingDim
  obtain ⟨tube, bounds⟩ := geometry moving chart cylinder ends param covered
  obtain ⟨endpoint, _, embedding, minimal, invariant, sides, variation⟩ := continuation moving dim movingDim
    (forcing moving sites angle quarter physical integral derivative chart param covered)
    (spectral moving sites chart low high window param member (branch low high window param member)
      (tails low high window param member) (matrices low high window param member))
    tube bounds (smooth moving dim movingDim tube) 1 zero_lt_one
  letI : Nonempty (Sphere (dim + 4)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have closed := round.2.1 (dim + 4) (Sphere (dim + 4)) endpoint embedding
  have stationary := (round.1 dim (Set.range endpoint) closed).2 minimal
  exact ⟨endpoint, embedding, stationary, invariant, sides,
    (exclude dim (by omega) (Set.range endpoint) invariant).2 closed stationary sides variation⟩

end Cartan.Glue
