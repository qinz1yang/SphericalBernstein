import Cartan.Lib.FrozenGradientWeakEquation
import Cartan.Lib.ScalarElliptic.Schauder.Elliptic.LegendreSystemHigherRegularity

noncomputable section

open Cartan.DivergenceJets InnerProductSpace Set Metric MeasureTheory Filter DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Topology NNReal

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

namespace Cartan.FrozenGradientSystem

variable {dim : ℕ}

theorem local_smooth_estimate {coeff : Space dim → Endomorphism dim} {center : Space dim} {lower cap : ℝ}
    (dimension : 1 ≤ dim) (lowerPos : 0 < lower) (centerMem : center ∈ ball (0 : Space dim) (3 / 2))
    (elliptic : ∀ vec, lower * ‖vec‖ ^ 2 ≤ inner ℝ (coeff center vec) vec)
    (capNonneg : 0 ≤ cap)
    (coeffLip : ∀ pos ∈ ball (0 : Space dim) (3 / 2), ∀ loc ∈ ball (0 : Space dim) (3 / 2),
      ‖coeff pos - coeff loc‖ ≤ cap * ‖pos - loc‖) :
    ∃ rad : ℝ, 0 < rad ∧ ∃ bound : ℝ, ∀ field : Space dim → Space dim, ContDiff ℝ ∞ field →
      (∀ pos ∈ ball (0 : Space dim) (3 / 2), ‖field pos‖ ≤ cap) →
      (∀ pos ∈ ball (0 : Space dim) (3 / 2), ∀ left right, inner ℝ (fderiv ℝ field pos left) right =
        inner ℝ (fderiv ℝ field pos right) left) →
      (∀ pos ∈ ball (0 : Space dim) (3 / 2), ∀ loc ∈ ball (0 : Space dim) (3 / 2),
        ‖tracePair (coeff pos) (fderiv ℝ field pos) - tracePair (coeff loc) (fderiv ℝ field loc)‖ ≤
          cap * ‖pos - loc‖ ^ (1 / 8 : ℝ)) →
      ∀ pos ∈ ball center rad, ∀ loc ∈ ball center rad,
        ‖fderiv ℝ field pos - fderiv ℝ field loc‖ ≤ bound * ‖pos - loc‖ ^ (1 / 8 : ℝ) := by
  let outer := ball (0 : Space dim) (3 / 2)
  let base := coeff center
  let trForm := tracePair (ContinuousLinearMap.id ℝ (Space dim))
  obtain ⟨factor, factorLip⟩ := principal_lipschitz base
  have coeffL : LipschitzOnWith ⟨cap, capNonneg⟩ coeff outer := LipschitzOnWith.of_dist_le_mul fun _ hp _ hq => by
    rw [dist_eq_norm, dist_eq_norm]; exact coeffLip _ hp _ hq
  have opL := factorLip.comp_lipschitzOnWith coeffL
  have atCenter := opL.continuousOn.continuousAt (isOpen_ball.mem_nhds centerMem)
  have near : (principal base ∘ coeff) ⁻¹' ball (principal base base) (lower / 2) ∈ 𝓝 center :=
    atCenter (Metric.ball_mem_nhds (principal base base) (half_pos lowerPos))
  have neighborhood := inter_mem (inter_mem near (isOpen_ball.mem_nhds centerMem)) (ball_mem_nhds center (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨radius, radiusPos, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
  have inc : ball center radius ⊆ outer := fun pos mem => (inside mem).1.2
  have close (pos) (mem : pos ∈ ball center radius) : ‖principal base (coeff pos) - principal base base‖ ≤ lower / 2 :=
    by simpa only [← dist_eq_norm] using
      (show dist (principal base (coeff pos)) (principal base base) < lower / 2 from (inside mem).1.1).le
  let size := max (max (lower / 2 + ‖principal base base‖) ((factor : ℝ) * cap)) (max (cap * ‖trForm‖) cap)
  have parSize : lower / 2 + ‖principal base base‖ ≤ size := (le_max_left ..).trans (le_max_left ..)
  have varSize : (factor : ℝ) * cap ≤ size := (le_max_right ..).trans (le_max_left ..)
  have srcSize : cap * ‖trForm‖ ≤ size := (le_max_left ..).trans (le_max_right ..)
  have supSize : cap ≤ size := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨bound, est⟩ := legendre_system_interior_c1alpha_estimate dim dim dimension (1 / 8) (by norm_num) (by norm_num)
    (lower / 2) size radius (half_pos lowerPos) radiusPos
  refine ⟨radius / 2, half_pos radiusPos, bound, fun field reg sup symm src => ?_⟩
  let source := fun pos => tracePair (coeff pos) (fderiv ℝ field pos)
  apply (est center (fun pos => principal base (coeff pos)) (fun pos => source pos • trForm) field _ _ _ _ _ _ _ _).2
  · exact fun pos mem => elliptic_of_close lowerPos.le elliptic (close pos mem)
  · intro pos mem first second
    have triangle := norm_sub_le (principal base (coeff pos) - principal base base) (-principal base base)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at triangle
    exact ((principal base (coeff pos)).le_opNorm₂ first second).trans (by gcongr; exact (triangle.trans (add_le_add (close pos mem) le_rfl)).trans parSize)
  · intro pos mem loc locMem first second
    have gapLe : ‖pos - loc‖ ≤ 1 := by
      have tri := dist_triangle pos center loc
      have one := Metric.mem_ball.mp (inside mem).2
      have two := Metric.mem_ball.mp (inside locMem).2
      rw [dist_comm center loc, dist_eq_norm pos loc] at tri
      linarith
    have power := Real.self_le_rpow_of_le_one (norm_nonneg _) gapLe (by norm_num : (1/8:ℝ) ≤ 1)
    change ‖(principal base (coeff pos) - principal base (coeff loc)) first second‖ ≤ _
    apply ((principal base (coeff pos) - principal base (coeff loc)).le_opNorm₂ ..).trans
    gcongr
    calc
      _ ≤ ((factor : ℝ) * cap) * ‖pos - loc‖ := by
        have osc := opL.dist_le_mul pos (inc mem) loc (inc locMem)
        rw [dist_eq_norm, dist_eq_norm] at osc
        exact osc
      _ ≤ size * ‖pos - loc‖ ^ (1/8:ℝ) := mul_le_mul varSize power (norm_nonneg _) (capNonneg.trans supSize)
  · intro pos mem loc locMem form
    change |source pos * trForm form - source loc * trForm form| ≤ _
    rw [← sub_mul, abs_mul]
    have estSrc := src pos (inc mem) loc (inc locMem)
    calc
      _ ≤ (cap * ‖pos - loc‖ ^ (1/8:ℝ)) * (‖trForm‖ * ‖form‖) :=
        mul_le_mul estSrc (trForm.le_opNorm form) (abs_nonneg _) (by positivity)
      _ = (cap * ‖trForm‖) * ‖pos - loc‖ ^ (1/8:ℝ) * ‖form‖ := by ring
      _ ≤ _ := by gcongr
  · exact fun pos mem => (sup pos (inc mem)).trans supSize
  · exact (reg.of_le (by simp)).contDiffOn
  · obtain ⟨own, ownEst⟩ := isLocallyHolderCk_of_contDiffOn_succ (Space dim) (Endomorphism dim) 0 (1/8)
      (fderiv ℝ field) univ (by norm_num) (by norm_num) isOpen_univ (reg.fderiv_right (by simp)).contDiffOn
      (closedBall center radius) (isCompact_closedBall ..) (subset_univ _)
    exact ⟨own, fun pos mem loc locMem => by simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map] using ownEst pos (ball_subset_closedBall mem) loc (ball_subset_closedBall locMem)⟩
  · exact weak_gradient_system base coeff reg isOpen_ball (fun pos mem => symm pos (inc mem)) (coeffL.continuousOn.mono inc)

end Cartan.FrozenGradientSystem
