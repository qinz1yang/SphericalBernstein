import Cartan.Lib.SpectralPlaneSaturation
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

noncomputable section

namespace Cartan.Spectral

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] [CompleteSpace Space]

theorem inner_shifted_operator (op : Space →L[ℝ] Space) (cut : ℝ) (vec : Space) :
    inner ℝ ((op - algebraMap ℝ _ cut) vec) vec = shiftedValue op cut vec := by
  simp [shiftedValue, ContinuousLinearMap.algebraMap_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_sub_left]

theorem notMem_spectrum_of_reducing_bounds (op : Space →L[ℝ] Space) {lower upper cut : ℝ}
    (hl : lower ≤ cut) (hu : cut < upper) (plane : Submodule ℝ Space)
    [plane.HasOrthogonalProjection] [FiniteDimensional ℝ plane]
    (comm : Commute op plane.starProjection)
    (negative : ∀ vec ∈ plane, vec ≠ 0 → shiftedValue op lower vec < 0)
    (nonnegative : ∀ vec ∈ planeᗮ, 0 ≤ shiftedValue op upper vec) : cut ∉ spectrum ℝ op := by
  let shifted := op - algebraMap ℝ (Space →L[ℝ] Space) cut
  have commute : Commute shifted plane.starProjection :=
    comm.sub_left (Algebra.commute_algebraMap_left _ _)
  have invariant := (ContinuousLinearMap.IsIdempotentElem.commute_iff
    plane.isIdempotentElem_starProjection).mp commute.symm
  rw [plane.range_starProjection, plane.ker_starProjection,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem,
    Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at invariant
  let left : plane →L[ℝ] plane := shifted.restrict invariant.1
  let right : planeᗮ →L[ℝ] planeᗮ := shifted.restrict invariant.2
  have leftInj : Function.Injective left := by
    apply (LinearMap.ker_eq_bot (f := left.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro vec hv
    by_contra hn
    have hneg := (shiftedValue_antitone op hl (vec : Space)).trans_lt
      (negative vec vec.property (by simpa using hn))
    have hz : shifted (vec : Space) = 0 := congrArg Subtype.val hv
    rw [← inner_shifted_operator, show (op - algebraMap ℝ _ cut) (vec : Space) = 0 from hz,
      inner_zero_left] at hneg
    exact (lt_irrefl _) hneg
  have leftSurj : Function.Surjective left :=
    (LinearMap.injective_iff_surjective (f := left.toLinearMap)).mp leftInj
  have rightUnit : IsUnit right := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map right
      (c := ⟨upper - cut, sub_nonneg.mpr hu.le⟩) (sub_pos.mpr hu)
    intro vec
    change ‖(vec : Space)‖ ^ 2 * (upper - cut) ≤ ‖inner ℝ (shifted (vec : Space)) (vec : Space)‖
    have bound := nonnegative _ vec.property
    rw [Real.norm_eq_abs, ← show shiftedValue op cut (vec : Space) = inner ℝ (shifted vec) vec from
      (inner_shifted_operator _ _ _).symm]
    apply le_trans _ (le_abs_self _)
    unfold shiftedValue at bound ⊢
    linarith
  have rightBij := ContinuousLinearMap.isUnit_iff_bijective.mp rightUnit
  suffices IsUnit shifted by simpa [shifted, spectrum.notMem_iff] using this.neg
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · apply (LinearMap.ker_eq_bot (f := shifted.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro vec hv
    have he : shifted vec = 0 := hv
    have hp : shifted (plane.starProjection vec) = 0 := by
      rw [show shifted (plane.starProjection vec) = plane.starProjection (shifted vec) from
        DFunLike.congr_fun commute.eq vec, he, map_zero]
    have hleft : left (plane.orthogonalProjectionOnto vec) = left 0 :=
      (Subtype.ext hp).trans (map_zero left).symm
    have hpzero : plane.starProjection vec = 0 := congrArg Subtype.val (leftInj hleft)
    let rest : planeᗮ := ⟨vec, (plane.starProjection_apply_eq_zero_iff).mp hpzero⟩
    have hright : right rest = right 0 := (Subtype.ext he).trans (map_zero right).symm
    exact congrArg Subtype.val (rightBij.1 hright)
  · intro vec
    obtain ⟨first, hfirst⟩ := leftSurj (plane.orthogonalProjectionOnto vec)
    obtain ⟨last, hlast⟩ := rightBij.2 ⟨vec - plane.starProjection vec, plane.sub_starProjection_mem_orthogonal vec⟩
    refine ⟨(first : Space) + (last : Space), ?_⟩
    rw [map_add, show shifted first = plane.starProjection vec from congrArg Subtype.val hfirst,
      show shifted last = vec - plane.starProjection vec from congrArg Subtype.val hlast,
      add_sub_cancel]

end Cartan.Spectral
