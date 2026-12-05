import Cartan.Lib.RoundPatchCalculus

open scoped InnerProductSpace
open Submodule Set

namespace Cartan.Round

theorem normal_multiple_of_frame {amb : ℕ} {ι : Type*} [Fintype ι] {frame : ι → Space amb}
    {pos normal other : Space amb} (hc : Fintype.card ι + 2 = amb) (ho : Orthonormal ℝ frame)
    (hp : pos ≠ 0) (hn : normal ≠ 0) (hpv : ∀ index, ⟪frame index, pos⟫_ℝ = 0)
    (hnv : ∀ index, ⟪frame index, normal⟫_ℝ = 0) (hwv : ∀ index, ⟪frame index, other⟫_ℝ = 0)
    (hpn : ⟪pos, normal⟫_ℝ = 0) (hpw : ⟪pos, other⟫_ℝ = 0) : ∃ scalar : ℝ, scalar • normal = other := by
  let tangent := span ℝ (range frame)
  have rank : Module.finrank ℝ tangent = Fintype.card ι := finrank_span_eq_card ho.linearIndependent
  letI : Fact (Module.finrank ℝ tangentᗮ = 2) := ⟨finrank_add_finrank_orthogonal' (by rwa [rank, finrank_euclideanSpace_fin])⟩
  have mem (vec : Space amb) (h : ∀ index, ⟪frame index, vec⟫_ℝ = 0) : vec ∈ tangentᗮ := by
    have hle : tangent ≤ (ℝ ∙ vec)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨index, rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr (h index)
    exact fun v hv => mem_orthogonal_singleton_iff_inner_left.mp (hle hv)
  let p : tangentᗮ := ⟨pos, mem pos hpv⟩
  let n : tangentᗮ := ⟨normal, mem normal hnv⟩
  let w : tangentᗮ := ⟨other, mem other hwv⟩
  have h := mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero (v := p) (w := n) (u := w)
    (fun eq => hp (congrArg Subtype.val eq)) (fun eq => hn (congrArg Subtype.val eq)) hpw hpn
  obtain ⟨scalar, heq⟩ := mem_span_singleton.mp h
  exact ⟨scalar, congrArg Subtype.val heq⟩

end Cartan.Round
