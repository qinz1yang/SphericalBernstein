import Cartan.Lib.InteriorSchauderBootstrap
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Cartan.DivergenceJets Cartan.DivergenceJets.Interior Cartan.EllipticRegularity
open Metric
open scoped ContDiff

namespace Cartan.WeakTraceInteriorJetData

variable {Index Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {dim : ℕ} {site : Index → Space dim} {domain : Set (Space dim)} {alpha radius cap : ℝ}
    {field : Index → Space dim → Target}

theorem zero_data (radiusPos : 0 < radius) (inside : ∀ idx, ball (site idx) radius ⊆ domain)
    (reg : ∀ idx, ContDiff ℝ ∞ (field idx)) (jets : ∀ idx, HolderJetBound domain 0 alpha cap (field idx)) :
    Bounded site alpha field := by
  refine ⟨radius, radiusPos, |cap|, abs_nonneg _, fun idx _ _ => (reg idx).contDiffAt, ?_, ?_⟩
  · intro idx point mem
    exact ((norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.trans_le ((jets idx).bounded 0 le_rfl point (inside idx mem))).trans (le_abs_self _)
  · intro idx point mem loc member
    have bound := (jets idx).holder point (inside idx mem) loc (inside idx member)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem first_data (radiusPos : 0 < radius) (inside : ∀ idx, ball (site idx) radius ⊆ domain)
    (positive : 0 < alpha) (small : alpha ≤ 1) (reg : ∀ idx, ContDiff ℝ ∞ (field idx))
    (jets : ∀ idx, HolderJetBound domain 1 alpha cap (field idx)) : Jets site alpha 1 field := by
  have firstSize (idx) (point) (mem : point ∈ ball (site idx) radius) : ‖fderiv ℝ (field idx) point‖ ≤ |cap| := by
    simpa only [norm_iteratedFDeriv_one] using ((jets idx).bounded 1 le_rfl point (inside idx mem)).trans (le_abs_self _)
  refine ⟨Bounded.of_derivative_bound positive small (abs_nonneg cap) ⟨radius, radiusPos, ?_⟩, ?_⟩
  · intro idx point mem
    refine ⟨(reg idx).contDiffAt, ?_, firstSize idx point mem⟩
    simpa only [norm_iteratedFDeriv_zero] using ((jets idx).bounded 0 (by decide) point (inside idx mem)).trans (le_abs_self _)
  · intro index
    have unit : ‖axis index‖ = 1 := by simp [axis]
    refine ⟨radius, radiusPos, |cap|, abs_nonneg _, ?_, ?_, ?_⟩
    · exact fun idx point _ => ((reg idx).contDiffAt.fderiv_right (by simp)).clm_apply contDiffAt_const
    · intro idx point mem
      simpa only [coordinate, unit, mul_one] using (fderiv ℝ (field idx) point).le_of_opNorm_le (firstSize idx point mem) (axis index)
    · intro idx point mem loc member
      let delta := iteratedFDeriv ℝ 1 (field idx) point - iteratedFDeriv ℝ 1 (field idx) loc
      have estimate := delta.le_opNorm (fun _ => axis index)
      have act : ‖coordinate field index idx point - coordinate field index idx loc‖ ≤ ‖delta‖ := by
        simpa only [delta, ContinuousMultilinearMap.sub_apply, iteratedFDeriv_one_apply, coordinate, unit,
          Finset.prod_const_one, mul_one] using estimate
      exact act.trans (((jets idx).holder point (inside idx mem) loc (inside idx member)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)))

end Cartan.WeakTraceInteriorJetData
