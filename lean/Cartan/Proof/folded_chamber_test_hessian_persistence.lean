import Cartan.Spec.folded_chamber_test_hessian_persistence

namespace Cartan.Proof

theorem folded_chamber_test_hessian_persistence : Cartan.Spec.folded_chamber_test_hessian_persistence := by
  intro param sectionMap height bounds smooth closed
  obtain ⟨plane, _, dimension, negative⟩ := bounds.center.2
  letI : Nontrivial plane := Module.nontrivial_of_finrank_eq_succ (n := 1) dimension
  obtain ⟨test, nonzero⟩ := exists_ne (0 : plane)
  refine ⟨test.val, ?_⟩
  have shifted := negative test.val test.property (fun eqZero => nonzero (Subtype.ext eqZero))
  have perturb := bounds.change height smooth closed 1 ⟨zero_le_one, le_rfl⟩ test.val
  simp only [one_mul] at perturb
  have upper := (le_abs_self _).trans perturb
  have weightedNonneg := (abs_nonneg _).trans perturb
  linarith only [shifted, upper, weightedNonneg]

end Cartan.Proof
