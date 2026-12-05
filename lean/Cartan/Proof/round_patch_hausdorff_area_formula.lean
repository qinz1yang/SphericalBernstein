import Cartan.Spec.round_patch_hausdorff_area_formula
import Cartan.Lib.PatchHausdorffInjectiveArea
import Cartan.Lib.PatchHausdorffGramDensity

open MeasureTheory Set
open Cartan.PatchHausdorffArea

namespace Cartan.Proof

theorem round_patch_hausdorff_area_formula : Cartan.Spec.round_patch_hausdorff_area_formula := by
  intro k
  refine ⟨(normalization (k + 4) : ℝ), normalization_pos (k + 4), ?_⟩
  intro surface chart domain hchart piece hpiece hsub
  obtain ⟨hopen, hsmooth, hregular, hembed, _⟩ := hchart
  have hderiv : ∀ base ∈ piece, HasFDerivWithinAt chart (fderiv ℝ chart base) piece base := by
    intro base hbase
    exact ((hsmooth.contDiffAt (hopen.mem_nhds (hsub hbase))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn chart domain := Set.injOn_iff_injective.mpr hembed.injective
  have harea := injective_area_formula_of_injective_derivative hpiece hderiv
    (fun base hbase => hregular base (hsub hbase)) (hinj.mono hsub)
  rw [show Module.finrank ℝ (Round.Space (k + 4)) = k + 4 from finrank_euclideanSpace_fin] at harea
  simpa only [Nat.cast_add, Nat.cast_ofNat] using harea.trans (integral_normDet_eq_gram chart piece)

end Cartan.Proof
