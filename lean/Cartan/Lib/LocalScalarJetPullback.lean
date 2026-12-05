import Mathlib

noncomputable section

open Filter Set Topology Metric
open scoped ContDiff

namespace Cartan.LocalScalarJetPullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bounded_jets {func : E → F} {base : E} (reg : ContDiffAt ℝ ∞ func base) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ᶠ pos in 𝓝 base,
      ‖iteratedFDeriv ℝ 1 func pos‖ ≤ bound ∧ ‖iteratedFDeriv ℝ 2 func pos‖ ≤ bound := by
  let first := ‖iteratedFDeriv ℝ 1 func base‖
  let second := ‖iteratedFDeriv ℝ 2 func base‖
  let bound := 1 + first + second
  have firstNonneg : 0 ≤ first := norm_nonneg _
  have secondNonneg : 0 ≤ second := norm_nonneg _
  have strictFirst : first < bound := by dsimp [bound]; linarith
  have strictSecond : second < bound := by dsimp [bound]; linarith
  refine ⟨bound, by dsimp [bound]; linarith, ?_⟩
  filter_upwards [(reg.continuousAt_iteratedFDeriv (k := 1) (by simp)).norm.eventually (gt_mem_nhds strictFirst),
    (reg.continuousAt_iteratedFDeriv (k := 2) (by simp)).norm.eventually (gt_mem_nhds strictSecond)] with arg hf hs
  exact ⟨hf.le, hs.le⟩

theorem pullback {foot : E → F} {base : E} (reg : ∀ᶠ site in 𝓝 base, ContDiffAt ℝ ∞ foot site) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ᶠ site in 𝓝 base, ∀ field : F → ℝ, ContDiff ℝ ∞ field → ∀ radius : ℝ,
      (∀ degree ≤ 2, ‖iteratedFDeriv ℝ degree field (foot site)‖ ≤ radius) →
      ‖fderiv ℝ (field ∘ foot) site‖ ≤ bound * radius ∧
      ‖iteratedFDeriv ℝ 2 (field ∘ foot) site‖ ≤ bound * radius := by
  obtain ⟨cap, capOne, bounds⟩ := bounded_jets reg.self_of_nhds
  obtain ⟨domain, hood, opened, sub⟩ := _root_.mem_nhds_iff.mp reg
  have smooth : ContDiffOn ℝ ∞ foot domain := fun pos mem => (show ContDiffAt ℝ ∞ foot pos from hood mem).contDiffWithinAt
  have capPos : 0 < cap := by linarith
  refine ⟨2*cap^2, by positivity, ?_⟩
  filter_upwards [bounds, opened.mem_nhds sub] with site jets member
  intro field fieldReg radius small
  have radiusPos : 0 ≤ radius := (norm_nonneg _).trans (small 0 (by decide))
  have estimate (degree : ℕ) (limit : degree ≤ 2) :
      ‖iteratedFDeriv ℝ degree (field ∘ foot) site‖ ≤ (degree.factorial : ℝ) * radius * cap ^ degree := by
    have atSite : ContDiffAt ℝ ∞ foot site := hood member
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv opened.uniqueDiffOn
      ((fieldReg.contDiffAt.comp site atSite).of_le (by simp : (degree : ℕ∞ω) ≤ ∞)) member]
    apply norm_iteratedFDerivWithin_comp_le (t := univ) fieldReg.contDiffOn smooth (by simp) uniqueDiffOn_univ
      opened.uniqueDiffOn (mapsTo_univ ..) member
    · intro index order
      rw [iteratedFDerivWithin_univ]
      exact small index (order.trans limit)
    · intro index positive order
      rw [iteratedFDerivWithin_eq_iteratedFDeriv opened.uniqueDiffOn (atSite.of_le (by simp)) member]
      have opts : index = 1 ∨ index = 2 := by omega
      rcases opts with rfl | rfl
      · simpa using jets.1
      · exact jets.2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr capOne) capPos.le])
  constructor
  · have ef := estimate 1 (by decide)
    rw [norm_iteratedFDeriv_one] at ef
    norm_num at ef
    exact ef.trans (by nlinarith [mul_nonneg radiusPos (show 0 ≤ 2*cap^2-cap by nlinarith [sq_nonneg (cap-1)])])
  · have es := estimate 2 le_rfl
    norm_num at es
    linarith only [es]

end Cartan.LocalScalarJetPullback
