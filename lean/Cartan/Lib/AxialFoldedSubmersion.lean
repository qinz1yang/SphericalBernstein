import Cartan.Lib.AxialMeridianLiftSet
import Cartan.Lib.PolarEvenRadialGerms

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.AxialFoldedSubmersion

open Cartan.Round Cartan.AxialMeridianStretch Cartan.AxialMeridianLiftSet

theorem full_of_section {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {field : F → G} {sectionMap : E → F} {source : E → G} {base : E}
    (hs : DifferentiableAt ℝ sectionMap base) (hf : DifferentiableAt ℝ field (sectionMap base))
    (germ : field ∘ sectionMap =ᶠ[𝓝 base] source) (full : Function.Surjective (fderiv ℝ source base)) :
    Function.Surjective (fderiv ℝ field (sectionMap base)) := by
  have equality := germ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp base hf hs] at equality
  intro value
  obtain ⟨vec, heq⟩ := full value
  exact ⟨fderiv ℝ sectionMap base vec, (DFunLike.congr_fun equality vec).trans heq⟩

theorem fold_pair {dim : ℕ} (law : Cartan.Polar.EvenRadialExtension dim)
    {arg : Meridian} (nonnegative : 0 ≤ arg.1) {direction : Space dim} (unit : ‖direction‖ = 1)
    {field : Meridian → ℝ × ℝ} (smooth : ∀ᶠ pos in 𝓝 arg, ContDiffAt ℝ ∞ field pos)
    (full : Function.Surjective (fderiv ℝ field arg))
    (even : arg.1 = 0 → ∀ᶠ pos in 𝓝 arg, field (-pos.1, pos.2) = field pos) :
    (∀ᶠ pos in 𝓝 (sectionMap direction arg), ContDiffAt ℝ ∞ (field ∘ fold dim) pos) ∧
    Function.Surjective (fderiv ℝ (field ∘ fold dim) (sectionMap direction arg)) := by
  have baseEq : fold dim (sectionMap direction arg) = arg := by rw [fold_section unit, abs_of_nonneg nonnegative]
  have nearFold := (fold_continuous dim).tendsto (sectionMap direction arg)
  rw [baseEq] at nearFold
  have hs : ∀ᶠ pos in 𝓝 (sectionMap direction arg), ContDiffAt ℝ ∞ (field ∘ fold dim) pos := by
    rcases nonnegative.eq_or_lt with hz | hpos
    · have argEq : ((0 : ℝ), arg.2) = arg := Prod.ext hz rfl
      have radial := PolarEvenRadialGerms.radialPair law (base := arg.2) (argEq.symm ▸ smooth)
        (argEq.symm ▸ even hz.symm)
      have blockTend := (blocks dim 6).continuous.tendsto (sectionMap direction arg)
      have blockEq : blocks dim 6 (sectionMap direction arg) = ((0 : Space dim), arg.2) := by
        simp [sectionMap, ← hz]
      rw [blockEq] at blockTend
      filter_upwards [blockTend.eventually radial] with pos h
      exact h.comp pos (blocks dim 6).contDiff.contDiffAt
    · have nearPos : ∀ᶠ pos in 𝓝 arg, 0 < pos.1 := (continuous_fst.tendsto arg).eventually (Ioi_mem_nhds hpos)
      filter_upwards [nearFold.eventually smooth, nearFold.eventually nearPos] with pos hf hp
      have nonzero : (blocks dim 6 pos).1 ≠ 0 := norm_pos_iff.mp hp
      exact hf.comp pos ((((blocks dim 6).contDiff.fst.contDiffAt.norm ℝ nonzero).prodMk
        (blocks dim 6).contDiff.snd.contDiffAt))
  have sectionEq : (field ∘ fold dim) ∘ sectionMap direction =ᶠ[𝓝 arg] field := by
    rcases nonnegative.eq_or_lt with hz | hpos
    · filter_upwards [even hz.symm] with pos hp
      change field (fold dim (sectionMap direction pos)) = field pos
      rw [fold_section unit]
      rcases le_total 0 pos.1 with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact hp
    · filter_upwards [(continuous_fst.tendsto arg).eventually (Ioi_mem_nhds hpos)] with pos hp
      change field (fold dim (sectionMap direction pos)) = field pos
      rw [fold_section unit, abs_of_pos hp]
  exact ⟨hs, full_of_section ((sectionMap_smooth direction).differentiable (by simp) _)
    (hs.self_of_nhds.differentiableAt (by simp)) sectionEq full⟩

end Cartan.AxialFoldedSubmersion
