import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.CutoffPullbackJetEstimate

variable {Domain Target : Type*} [NormedAddCommGroup Domain] [NormedSpace ℝ Domain]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] {order : ℕ}

private theorem compact_jet_majorant {field : Domain → Target} {carrier : Set Domain}
    (smooth : ContDiff ℝ order field) (compact : IsCompact carrier) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ degree ≤ order, ∀ point ∈ carrier,
      ‖iteratedFDeriv ℝ degree field point‖ ≤ bound := by
  classical
  have each (index : Fin (order + 1)) : ∃ bound : ℝ, ∀ point ∈ carrier,
      ‖iteratedFDeriv ℝ index.val field point‖ ≤ bound :=
    compact.exists_bound_of_continuousOn (smooth.continuous_iteratedFDeriv
      (by exact_mod_cast Nat.le_of_lt_succ index.isLt)).continuousOn
  choose bounds estimates using each
  let total := ∑ index, |bounds index|
  refine ⟨max 1 total, le_max_left .., ?_⟩
  intro degree allowed point member
  let index : Fin (order + 1) := ⟨degree, Nat.lt_succ_of_le allowed⟩
  exact (estimates index point member).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun entry => |bounds entry|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ index)).trans (le_max_right 1 total)))

theorem exists_bound {cutoff : Domain → ℝ} {foot : Domain → Target}
    (cutSmooth : ContDiff ℝ order cutoff) (compact : HasCompactSupport cutoff)
    (footSmooth : ContDiff ℝ order foot) :
    ∃ factor : ℝ, 0 < factor ∧ ∀ {offset : Target → ℝ}, ContDiff ℝ order offset →
      ∀ {radius : ℝ}, 0 ≤ radius →
      (∀ degree ≤ order, ∀ point ∈ tsupport cutoff,
        ‖iteratedFDeriv ℝ degree offset (foot point)‖ ≤ radius) →
      ∀ degree ≤ order, ∀ point,
        ‖iteratedFDeriv ℝ degree (fun arg => cutoff arg * offset (foot arg)) point‖ ≤
          factor * radius := by
  obtain ⟨cutCap, cutOne, cutBound⟩ := compact_jet_majorant cutSmooth compact.isCompact
  obtain ⟨footCap, footOne, footBound⟩ := compact_jet_majorant footSmooth compact.isCompact
  have cutPos : 0 < cutCap := lt_of_lt_of_le zero_lt_one cutOne
  have footPos : 0 < footCap := lt_of_lt_of_le zero_lt_one footOne
  let compFactor : ℝ := order.factorial * footCap ^ order
  have compPos : 0 < compFactor := by dsimp [compFactor]; positivity
  let factor : ℝ := 2 ^ order * cutCap * compFactor
  have factorPos : 0 < factor := by dsimp [factor]; positivity
  refine ⟨factor, factorPos, ?_⟩
  intro offset offsetSmooth radius radiusNonneg small degree allowed point
  by_cases member : point ∈ tsupport cutoff
  · have pull (index : ℕ) (indexLe : index ≤ order) :
        ‖iteratedFDeriv ℝ index (offset ∘ foot) point‖ ≤ compFactor * radius := by
      have chain := norm_iteratedFDeriv_comp_le offsetSmooth footSmooth
        (show (index : ℕ∞ω) ≤ order by exact_mod_cast indexLe) point
        (fun entry entryLe => small entry (entryLe.trans indexLe) point member)
        (fun entry entryPos entryLe => (footBound entry (entryLe.trans indexLe) point member).trans
          (le_self_pow₀ footOne (by omega : entry ≠ 0)))
      refine chain.trans ?_
      calc
        _ = ((index.factorial : ℝ) * footCap ^ index) * radius := by ring
        _ ≤ compFactor * radius := mul_le_mul_of_nonneg_right
          (mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le indexLe))
            (pow_le_pow_right₀ footOne indexLe) (by positivity) (by positivity)) radiusNonneg
    have binomial : (∑ index ∈ Finset.range (degree + 1), (degree.choose index : ℝ)) = 2 ^ degree := by
      exact_mod_cast Nat.sum_range_choose degree
    calc
      _ ≤ _ := norm_iteratedFDeriv_mul_le cutSmooth (offsetSmooth.comp footSmooth) point
        (show (degree : ℕ∞ω) ≤ order by exact_mod_cast allowed)
      _ ≤ ∑ index ∈ Finset.range (degree + 1),
          (degree.choose index : ℝ) * (cutCap * (compFactor * radius)) := by
        apply Finset.sum_le_sum
        intro index inside
        have indexLe : index ≤ degree := Nat.le_of_lt_succ (Finset.mem_range.mp inside)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (cutBound index (indexLe.trans allowed) point member)
          (pull (degree - index) ((Nat.sub_le ..).trans allowed)) (norm_nonneg _) cutPos.le) (by positivity)
      _ = (2 : ℝ) ^ degree * (cutCap * (compFactor * radius)) := by rw [← Finset.sum_mul, binomial]
      _ ≤ (2 : ℝ) ^ order * (cutCap * (compFactor * radius)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) allowed) (by positivity)
      _ = factor * radius := by dsimp [factor]; ring
  · have vanish : iteratedFDeriv ℝ degree (fun arg => cutoff arg * offset (foot arg)) point = 0 := by
      by_contra nonzero
      exact member (tsupport_mul_subset_left (support_iteratedFDeriv_subset
        (𝕜 := ℝ) (f := fun arg => cutoff arg * offset (foot arg)) degree nonzero))
    rw [vanish, norm_zero]
    exact mul_nonneg factorPos.le radiusNonneg

end Cartan.CutoffPullbackJetEstimate
