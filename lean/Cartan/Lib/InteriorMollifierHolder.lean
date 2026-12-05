import Cartan.Lib.InteriorMollifierBounds

noncomputable section

open Cartan.DivergenceJets Cartan.InteriorJetAveraging Cartan.EllipticRegularity Filter Set
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000

namespace Cartan.InteriorMollifierHolder

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  [CompleteSpace Target]

theorem average_jet {order degree : ℕ} (degreeLe : degree ≤ order) (low : degree ≤ 1)
    {field : Space dim → Target} (regular : ContDiff ℝ order field) (compact : HasCompactSupport field)
    (scale : ℝ) (point : Space dim) : iteratedFDeriv ℝ degree (average scale field) point =
      average scale (iteratedFDeriv ℝ degree field) point := by
  rcases (show degree = 0 ∨ degree = 1 by omega) with rfl | rfl
  · rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact map_average (continuousMultilinearCurryFin0 ℝ (Space dim) Target).symm.toContinuousLinearEquiv.toContinuousLinearMap
      regular.continuous scale point
  · have first : ContDiff ℝ 1 field := regular.of_le (by exact_mod_cast degreeLe)
    have continuous := first.continuous_fderiv one_ne_zero
    obtain ⟨cap, bound⟩ := continuous.bounded_above_of_compact_support (compact.fderiv ℝ)
    let curryMap := (continuousMultilinearCurryFin1 ℝ (Space dim) Target).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have identify (value : Space dim → Target) : iteratedFDeriv ℝ 1 value = curryMap ∘ fderiv ℝ value := by
      funext base
      ext tuple
      change iteratedFDeriv ℝ 1 value base tuple = (continuousMultilinearCurryFin1 ℝ (Space dim) Target).symm (fderiv ℝ value base) tuple
      rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
    rw [identify, identify, Function.comp_apply, average_fderiv first bound]
    exact map_average curryMap continuous scale point

theorem sampled_holder {site domain : Set (Space dim)} {field extension : Space dim → Target}
    {order : ℕ} {exponent bound scale : ℝ} (low : order ≤ 1) (nonzero : scale ≠ 0)
    (original : HolderJetBound site order exponent bound field) (regular : ContDiff ℝ order extension)
    (compact : HasCompactSupport extension)
    (sample : ∀ point ∈ domain, ∀ shift : Space dim, ‖shift‖ < 1 →
      point - scale • shift ∈ site ∧ extension =ᶠ[𝓝 (point - scale • shift)] field) :
    HolderJetBound domain order exponent bound (average scale extension) := by
  refine ⟨((smooth_average nonzero regular.continuous).of_le (by simp)).contDiffOn, ?_, ?_⟩
  · intro degree degreeLe point member
    rw [average_jet degreeLe (degreeLe.trans low) regular compact]
    apply norm_average_le
    intro shift shiftSmall
    obtain ⟨inside, equal⟩ := sample point member shift shiftSmall
    rw [(equal.iteratedFDeriv (𝕜 := ℝ) degree).eq_of_nhds]
    exact original.bounded degree degreeLe _ inside
  · intro point member other otherMember
    rw [average_jet le_rfl low regular compact, average_jet le_rfl low regular compact]
    apply InteriorMollifierBounds.difference_bound (regular.continuous_iteratedFDeriv (by rfl))
    intro shift shiftSmall
    obtain ⟨inside, equal⟩ := sample point member shift shiftSmall
    obtain ⟨otherInside, otherEqual⟩ := sample other otherMember shift shiftSmall
    rw [(equal.iteratedFDeriv (𝕜 := ℝ) order).eq_of_nhds,
      (otherEqual.iteratedFDeriv (𝕜 := ℝ) order).eq_of_nhds]
    simpa only [sub_sub_sub_cancel_right] using original.holder _ inside _ otherInside

end Cartan.InteriorMollifierHolder
