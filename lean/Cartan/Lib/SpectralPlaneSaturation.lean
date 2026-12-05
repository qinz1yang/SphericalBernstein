import Cartan.Lib.SpectralFormIndex
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

noncomputable section

namespace Cartan.Spectral

open Submodule

variable {Space : Type*} [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] [CompleteSpace Space]

theorem shiftedValue_antitone (op : Space →L[ℝ] Space) {lower upper : ℝ}
    (hle : lower ≤ upper) (vec : Space) : shiftedValue op upper vec ≤ shiftedValue op lower vec :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) _

theorem shiftedValue_split (op : Space →L[ℝ] Space) (cut : ℝ) (plane : Submodule ℝ Space)
    [plane.HasOrthogonalProjection] (comm : Commute op plane.starProjection) (vec : Space) :
    shiftedValue op cut vec = shiftedValue op cut (plane.starProjection vec) +
      shiftedValue op cut (vec - plane.starProjection vec) := by
  let head := plane.starProjection vec
  let tail := vec - head
  have hhead : head ∈ plane := plane.starProjection_apply_mem _
  have htail : tail ∈ planeᗮ := plane.sub_starProjection_mem_orthogonal vec
  have hsplit : head + tail = vec := add_sub_cancel _ _
  have hop : op head ∈ plane := by
    rw [show op head = plane.starProjection (op vec) from DFunLike.congr_fun comm.eq vec]
    exact plane.starProjection_apply_mem _
  have hoptail : op tail ∈ planeᗮ := by
    apply (Submodule.starProjection_apply_eq_zero_iff plane).mp
    change plane.starProjection (op tail) = 0
    rw [← show op (plane.starProjection tail) = plane.starProjection (op tail) from
      DFunLike.congr_fun comm.eq tail, (Submodule.starProjection_apply_eq_zero_iff plane).mpr htail, map_zero]
  have cross := (Submodule.mem_orthogonal _ _).mp htail head hhead
  have crossLeft := (Submodule.mem_orthogonal _ _).mp htail (op head) hop
  have crossRight := (Submodule.mem_orthogonal' _ _).mp hoptail head hhead
  change shiftedValue op cut vec = shiftedValue op cut head + shiftedValue op cut tail
  conv_lhs => rw [← hsplit]
  simp only [shiftedValue, map_add, inner_add_left, inner_add_right,
    crossLeft, crossRight, norm_add_sq_real, cross]
  ring

theorem finite_plane_saturation (op : Space →L[ℝ] Space) {lower upper : ℝ} {count : ℕ}
    (hle : lower ≤ upper) (brackets : BracketsIndex count (shiftedValue op upper) (shiftedValue op lower))
    (plane : Submodule ℝ Space) [plane.HasOrthogonalProjection]
    (comm : Commute op plane.starProjection)
    (negative : ∀ vec ∈ plane, vec ≠ 0 → shiftedValue op upper vec < 0)
    (nonnegative : ∀ vec ∈ planeᗮ, 0 ≤ shiftedValue op upper vec) :
    FiniteDimensional ℝ plane ∧ Module.finrank ℝ plane = count ∧
    ∀ vec ∈ plane, vec ≠ 0 → shiftedValue op lower vec < 0 := by
  classical
  obtain ⟨excluded, trial, hfin, hdim, htrial⟩ := brackets
  letI := hfin
  let imageMap := plane.starProjection.toLinearMap.comp trial.subtype
  have lowerNonneg (vec : Space) (hv : vec ∈ planeᗮ) : 0 ≤ shiftedValue op lower vec :=
    (nonnegative vec hv).trans (shiftedValue_antitone op hle vec)
  have inj : Function.Injective imageMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro vec hv
    by_contra hn
    have hz : plane.starProjection (vec : Space) = 0 := hv
    exact (htrial _ vec.property (by simpa using hn)).not_ge
      (lowerNonneg _ ((Submodule.starProjection_apply_eq_zero_iff plane).mp hz))
  let image := LinearMap.range imageMap
  have himg : image ≤ plane := by rintro _ ⟨vec, rfl⟩; exact plane.starProjection_apply_mem _
  have dim : Module.finrank ℝ image = count := (LinearMap.finrank_range_of_inj inj).trans hdim
  have eq : image = plane := by
    apply le_antisymm himg
    intro vec hv
    by_contra hn
    let line := Submodule.span ℝ {vec}
    have hlePlane : image ⊔ line ≤ plane := sup_le himg (Submodule.span_le.mpr (by simpa))
    apply excluded
    refine ⟨image ⊔ line, inferInstance, ?_, fun other ho => negative _ (hlePlane ho)⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq image line
    have hd : Disjoint image line := Submodule.disjoint_span_singleton_of_notMem hn
    rw [hd.eq_bot, finrank_bot, add_zero, dim] at h
    rw [h, show Module.finrank ℝ line = 1 from finrank_span_singleton (fun he => hn (he ▸ image.zero_mem))]
  refine ⟨eq ▸ (inferInstance : FiniteDimensional ℝ image), eq ▸ dim, ?_⟩
  intro vec hv hn
  obtain ⟨test, rfl⟩ : vec ∈ image := eq.symm ▸ hv
  have htest : (test : Space) ≠ 0 := fun he => hn (by change plane.starProjection (test : Space) = 0; simp [he])
  have htotal := htrial _ test.property htest
  have hadd := shiftedValue_split op lower plane comm (test : Space)
  have htail := lowerNonneg _ (plane.sub_starProjection_mem_orthogonal (test : Space))
  change shiftedValue op lower (plane.starProjection (test : Space)) < 0
  linarith

end Cartan.Spectral
