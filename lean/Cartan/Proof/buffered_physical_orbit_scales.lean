import Cartan.Spec.buffered_physical_orbit_scales
import Cartan.Lib.FoldedBufferSampleRecovery

namespace Cartan.Proof

open Set FoldedBufferRadialRecovery FoldedBufferSampleRecovery FoldedGapSpectralRecovery
  FoldedMeridianUndilation FoldedSquareTube

private theorem orbitScale_of_zero_imp {source target : ℝ} (sourceNonneg : 0 ≤ source)
    (targetNonneg : 0 ≤ target) (collapse : target = 0 → source = 0) :
    ∃ factor > (0 : ℝ), factor * source ≤ target := by
  rcases eq_or_lt_of_le sourceNonneg with zero | positive
  · exact ⟨1, one_pos, by rwa [← zero, mul_zero]⟩
  · have targetPos := lt_of_le_of_ne targetNonneg (fun eq => positive.ne' (collapse eq.symm))
    exact ⟨target / source, div_pos targetPos positive, (div_mul_cancel₀ target positive.ne').le⟩

theorem buffered_physical_orbit_scales : Cartan.Spec.buffered_physical_orbit_scales := by
  intro sectionMap param paramPos buffer ⟨beta, label⟩ siteMem unit
  change beta ∈ Ioc 0 (Real.pi / 2) ∧ label ∈ labels at siteMem
  obtain ⟨⟨betaPos, betaMax⟩, valid⟩ := siteMem
  change ‖sectionMap beta label‖ = 1 at unit
  have betaMem : beta ∈ angles := ⟨betaPos.le, betaMax⟩
  let image := physical param (sectionMap beta label)
  have cosNonneg : 0 ≤ Real.cos beta :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], betaMax⟩
  obtain ⟨weight, weightPos, axialEq⟩ := physical_axial paramPos unit
  have axialNonneg : 0 ≤ image 2 := axialEq ▸ mul_nonneg weightPos.le (axial_nonneg buffer betaMem valid)
  have axialCollapse (zero : image 2 = 0) : Real.cos beta = 0 := by
    have origZero := (mul_eq_zero.mp (axialEq.symm.trans zero)).resolve_left weightPos.ne'
    rw [beta_end_of_axial_zero buffer betaMem valid origZero, Real.cos_pi_div_two]
  obtain ⟨axialScale, axialPos, axialBound⟩ := orbitScale_of_zero_imp cosNonneg axialNonneg axialCollapse
  have sinNonneg := Real.sin_nonneg_of_nonneg_of_le_pi betaPos.le (by linarith [Real.pi_pos])
  have sourceNonneg (index : Fin 3) : 0 ≤ Real.sin beta * sourceGap label index :=
    mul_nonneg sinNonneg (source_gap_nonneg valid index)
  have each (index : Fin 3) : ∃ factor > (0 : ℝ),
      factor * (Real.sin beta * sourceGap label index) ≤ planeGap image index := by
    obtain ⟨nonneg, collapse⟩ := physical_gaps buffer paramPos betaMem valid unit index
    apply orbitScale_of_zero_imp (sourceNonneg index) nonneg
    intro zero
    exact (source_gap beta label index).symm.trans (collapse zero)
  choose scale scalePos bound using each
  obtain ⟨least, minimal⟩ := Finite.exists_min scale
  unfold FoldedLiftChords.OrbitScaleAt
  rw [physical_eq]
  refine ⟨min axialScale (scale least), lt_min axialPos (scalePos least), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) cosNonneg).trans axialBound
  · intro index
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (minimal index))
      (sourceNonneg index)).trans (bound index)

end Cartan.Proof
