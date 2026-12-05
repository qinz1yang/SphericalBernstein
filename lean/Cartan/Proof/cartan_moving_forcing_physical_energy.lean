import Cartan.Spec.cartan_moving_forcing_physical_energy

namespace Cartan.Proof

theorem cartan_moving_forcing_physical_energy : Cartan.Spec.cartan_moving_forcing_physical_energy := by
  intro moving _ _ _ hphysical _ _ _ param hparam
  have node : ∃ index : Fin 4, param = 3 / (7 + 2 * (index.val : ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hparam
    rcases hparam with rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  obtain ⟨index, rfl⟩ := node
  refine lt_of_le_of_lt (hphysical index).1 ?_
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  norm_num [Matrix.cons_val_zero]

end Cartan.Proof
