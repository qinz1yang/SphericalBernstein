import Cartan.Lib.EulerHolderTaylor
import Cartan.Lib.BoundedSchauderGraphJets
import Cartan.Lib.SchauderJetConvexBounds

noncomputable section

namespace Cartan.EulerTaylorPatchPullback

open EulerHolderTaylor PhysicalSchauderAtlas Set
open scoped Topology

variable {dim amb : ℕ} {carrier : Set (Vec amb)}

def transfer (patch : Patch dim amb carrier) : (Vec dim → ℝ) →ₗ[ℝ] (Vec amb → ℝ) where
  toFun field point := patch.cutoff point * field (patch.project (point - patch.origin))
  map_add' first second := by funext point; exact mul_add ..
  map_smul' scalar field := by funext point; exact mul_left_comm ..

private theorem value_bound {domain : Set (Vec dim)} {cap : ℝ} {field : Vec dim → ℝ}
    (estimate : Bound domain cap field) (point : Vec dim) (member : point ∈ domain) :
    ‖field point‖ ≤ cap := by
  simpa only [norm_iteratedFDeriv_zero] using estimate.bounded 0 le_rfl point member

private theorem difference_bound {domain : Set (Vec dim)} {cap : ℝ} {field : Vec dim → ℝ}
    (estimate : Bound domain cap field) (point : Vec dim) (member : point ∈ domain)
    (other : Vec dim) (otherMem : other ∈ domain) :
    ‖field point - field other‖ ≤ cap * ‖point - other‖ ^ (1 / 8 : ℝ) := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map] using estimate.holder point member other otherMem

theorem transfer_bound (patch : Patch dim amb carrier) :
    ∃ factor : ℝ, 0 < factor ∧ ∀ {cap field}, Bound (ball dim 2) cap field →
      Bound univ (factor * cap) (transfer patch field) := by
  obtain ⟨weight, weightNonneg, weightJets⟩ := SchauderJetConvexBounds.compact_cutoff_jets
    patch.cutoff patch.cutoffRegular patch.cutoffCompact (beta := 1 / 8) (by norm_num) (by norm_num)
  have cutoffBound : Bound univ weight patch.cutoff := weightJets 0 (by decide)
  let coord (point : Vec amb) := patch.project (point - patch.origin)
  have coordContinuous : Continuous coord := patch.project.continuous.comp (continuous_id.sub continuous_const)
  have active (point : Vec amb) (member : point ∈ tsupport patch.cutoff) : coord point ∈ ball dim 2 :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) (patch.cutoffInside point member)
  have vanish (point : Vec amb) (outside : coord point ∉ ball dim 2) : patch.cutoff point = 0 := by
    by_contra nonzero
    exact outside (active point (subset_closure nonzero))
  let power := ‖patch.project‖ ^ (1 / 8 : ℝ)
  have powerNonneg : 0 ≤ power := Real.rpow_nonneg (norm_nonneg _) _
  let factor := 1 + weight + weight * power
  have factorPos : 0 < factor := by dsimp [factor]; positivity
  have weightLe : weight ≤ factor := by dsimp [factor]; linarith [mul_nonneg weightNonneg powerNonneg]
  have bothLe : weight + weight * power ≤ factor := by dsimp [factor]; linarith
  refine ⟨factor, factorPos, ?_⟩
  intro cap field estimate
  have capNonneg : 0 ≤ cap := (norm_nonneg _).trans (value_bound estimate 0 (Metric.mem_ball_self (by norm_num)))
  have regular : Continuous (transfer patch field) := by
    apply continuous_iff_continuousAt.mpr
    intro point
    by_cases member : coord point ∈ ball dim 2
    · exact patch.cutoffRegular.continuous.continuousAt.mul
        ((estimate.regular.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds member)).comp coordContinuous.continuousAt)
    · have outside : point ∉ tsupport patch.cutoff := fun mem => member (active point mem)
      have zeroNear : transfer patch field =ᶠ[𝓝 point] (fun _ => (0 : ℝ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with arg zeroAt
        change patch.cutoff arg * field (coord arg) = 0
        rw [show patch.cutoff arg = 0 from zeroAt, zero_mul]
      exact continuousAt_const.congr_of_eventuallyEq zeroNear
  apply BoundedSchauderGraphJets.holderJetBoundZero regular.continuousOn
  · intro point _
    change ‖patch.cutoff point * field (coord point)‖ ≤ _
    by_cases member : coord point ∈ ball dim 2
    · rw [norm_mul]
      exact mul_le_mul ((value_bound cutoffBound point (mem_univ _)).trans weightLe)
        (value_bound estimate _ member) (norm_nonneg _) factorPos.le
    · rw [vanish point member, zero_mul, norm_zero]
      exact mul_nonneg factorPos.le capNonneg
  · have edge (point other : Vec amb) (member : coord point ∈ ball dim 2) (zeroAt : patch.cutoff other = 0) :
        ‖transfer patch field point - transfer patch field other‖ ≤ factor * cap * ‖point - other‖ ^ (1 / 8 : ℝ) := by
      have delta := difference_bound cutoffBound point (mem_univ _) other (mem_univ _)
      rw [zeroAt, sub_zero] at delta
      change ‖patch.cutoff point * field (coord point) - patch.cutoff other * field (coord other)‖ ≤ _
      rw [zeroAt, zero_mul, sub_zero, norm_mul]
      calc
        _ ≤ (weight * ‖point - other‖ ^ (1 / 8 : ℝ)) * cap :=
          mul_le_mul delta (value_bound estimate _ member) (norm_nonneg _) (by positivity)
        _ = weight * cap * ‖point - other‖ ^ (1 / 8 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weightLe capNonneg) (by positivity)
    intro point _ other _
    by_cases member : coord point ∈ ball dim 2
    · by_cases otherMem : coord other ∈ ball dim 2
      · have distance : ‖coord point - coord other‖ ≤ ‖patch.project‖ * ‖point - other‖ := by
          simpa only [coord, ← map_sub, sub_sub_sub_cancel_right] using patch.project.le_opNorm (point - other)
        have distancePower := Real.rpow_le_rpow (norm_nonneg _) distance (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at distancePower
        have chartDiff : ‖field (coord point) - field (coord other)‖ ≤ cap * (power * ‖point - other‖ ^ (1 / 8 : ℝ)) :=
          (difference_bound estimate _ member _ otherMem).trans (mul_le_mul_of_nonneg_left distancePower capNonneg)
        change ‖patch.cutoff point * field (coord point) - patch.cutoff other * field (coord other)‖ ≤ _
        calc
          _ = ‖(patch.cutoff point - patch.cutoff other) * field (coord point) +
              patch.cutoff other * (field (coord point) - field (coord other))‖ := by congr 1; ring
          _ ≤ _ := norm_add_le ..
          _ ≤ (weight * ‖point - other‖ ^ (1 / 8 : ℝ)) * cap + weight * (cap * (power * ‖point - other‖ ^ (1 / 8 : ℝ))) := by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul (difference_bound cutoffBound point (mem_univ _) other (mem_univ _))
              (value_bound estimate _ member) (norm_nonneg _) (by positivity))
              (mul_le_mul (value_bound cutoffBound other (mem_univ _)) chartDiff (norm_nonneg _) weightNonneg)
          _ = (weight + weight * power) * cap * ‖point - other‖ ^ (1 / 8 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bothLe capNonneg) (by positivity)
      · exact edge point other member (vanish other otherMem)
    · by_cases otherMem : coord other ∈ ball dim 2
      · simpa only [norm_sub_rev (transfer patch field other) (transfer patch field point), norm_sub_rev other point] using
          edge other point otherMem (vanish point member)
      · change ‖patch.cutoff point * field (coord point) - patch.cutoff other * field (coord other)‖ ≤ _
        rw [vanish point member, vanish other otherMem, zero_mul, zero_mul, sub_self, norm_zero]
        positivity

end Cartan.EulerTaylorPatchPullback
