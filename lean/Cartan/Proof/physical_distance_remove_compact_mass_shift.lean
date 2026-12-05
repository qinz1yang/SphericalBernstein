import Cartan.Spec.physical_distance_remove_compact_mass_shift
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder

theorem physical_distance_remove_compact_mass_shift :
    Cartan.Spec.physical_distance_remove_compact_mass_shift := by
  intro dim center height strong target inclusion linearization shift hessian trivialKernel compact shifted
  have kernel (field : strong.Carrier) (vanishes : linearization field = 0) : field = 0 := by
    obtain ⟨constant, _, bound⟩ := strong.extensionBound
    have signed : SignedC2 dim center (strong.rep field) :=
      ⟨contDiffOn_univ.mp (bound field).regular, (strong.signed field).1, (strong.signed field).2⟩
    apply strong.faithful
    apply trivialKernel (strong.rep field) signed
    intro test signedTest
    simpa [vanishes, massPair, sectionHeight, chamberIntegral] using hessian field test signedTest
  obtain ⟨shiftEquiv, shiftEq⟩ := shifted
  let compactPart : strong.Carrier →L[ℝ] strong.Carrier :=
    (shiftEquiv.symm : target.Carrier →L[ℝ] strong.Carrier).comp (shift • inclusion)
  have compactPart_compact : IsCompactOperator compactPart :=
    (compact.smul shift).clm_comp (shiftEquiv.symm : target.Carrier →L[ℝ] strong.Carrier)
  have factor (field : strong.Carrier) :
      shiftEquiv ((1 - compactPart) field) = linearization field := by
    change shiftEquiv (field - shiftEquiv.symm ((shift • inclusion) field)) = _
    rw [map_sub, shiftEquiv.apply_symm_apply]
    change (shiftEquiv : strong.Carrier →L[ℝ] target.Carrier) field - _ = _
    rw [shiftEq, ContinuousLinearMap.add_apply, add_sub_cancel_right]
  rcases compactPart_compact.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with
    eigenvalue | resolvent
  · obtain ⟨field, eigenvector⟩ := eigenvalue.exists_hasEigenvector
    have fixedPoint : compactPart field = field := by simpa using eigenvector.apply_eq_smul
    have vanishes : linearization field = 0 := by
      rw [← factor field]
      simp [fixedPoint]
    exact (eigenvector.2 (kernel field vanishes)).elim
  · obtain ⟨unit, unitEq⟩ : IsUnit (1 - compactPart) := by
      simpa using spectrum.mem_resolventSet_iff.mp resolvent
    refine ⟨(ContinuousLinearEquiv.ofUnit unit).trans shiftEquiv, ?_⟩
    ext field
    change shiftEquiv ((unit : strong.Carrier →L[ℝ] strong.Carrier) field) = linearization field
    rw [unitEq]
    exact factor field

end Cartan.Proof
