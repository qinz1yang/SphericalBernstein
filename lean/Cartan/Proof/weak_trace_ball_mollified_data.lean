import Cartan.Spec.weak_trace_ball_mollified_data
import Cartan.Glue.divergence_first_jet_interior_estimates
import Cartan.Lib.InteriorMollifierCutoff
import Cartan.Lib.InteriorMollifierEllipticity
import Cartan.Lib.InteriorMollifierHolder

noncomputable section

open Metric Filter Set Cartan.InteriorJetAveraging Cartan.InteriorMollifierCutoff
open Cartan.EllipticRegularity Cartan.WeakTraceBallApproximation
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

namespace Cartan.Proof

theorem weak_trace_ball_mollified_data : Cartan.Spec.weak_trace_ball_mollified_data := by
  intro dim _ coeff load loadBound loadJets center centerMem
  obtain ⟨lower, upper, lowerPos, elliptic⟩ := coeff.elliptic
  obtain ⟨coeffBound, principalJets, potentialJets, _⟩ := coeff.regular
  let bound := max 1 (max coeffBound loadBound)
  have boundPos : 0 < bound := zero_lt_one.trans_le (le_max_left ..)
  have coeffLe : coeffBound ≤ bound := (le_max_left ..).trans (le_max_right ..)
  have loadLe : loadBound ≤ bound := (le_max_right ..).trans (le_max_right ..)
  let radius := min (1 / 16 : ℝ) (lower / (8 * bound))
  have radiusPos : 0 < radius := lt_min (by norm_num) (div_pos lowerPos (by positivity))
  have radiusSmall : radius ≤ 1 / 16 := min_le_left ..
  have absorb : 8 * radius ^ 2 * bound ≤ lower := by
    have linear := (le_div_iff₀ (show 0 < 8 * bound by positivity)).mp (show radius ≤ lower / (8 * bound) from min_le_right ..)
    have squared : radius ^ 2 ≤ radius := by nlinarith [mul_nonneg radiusPos.le (show 0 ≤ 1 - radius by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right squared boundPos.le]
  let cutoff : ContDiffBump center := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  have cutoffInside : closedBall center cutoff.rOut ⊆ PhysicalSchauderAtlas.ball dim 2 := by
    intro point member
    have distPoint : dist point center ≤ 3 / 8 := mem_closedBall.mp member
    have distCenter : dist center 0 ≤ 3 / 2 := mem_closedBall.mp centerMem
    exact mem_ball.mpr ((dist_triangle point center 0).trans_lt (by linarith))
  have innerInside : ball center cutoff.rIn ⊆ PhysicalSchauderAtlas.ball dim 2 :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall cutoff.rIn_lt_rOut.le)).trans cutoffInside
  have ballInside : closedBall center radius ⊆ ball center cutoff.rIn :=
    closedBall_subset_ball (show radius < 1 / 4 by linarith)
  let scales (index : ℕ) := (radius / 2) * (1 / ((index : ℝ) + 1))
  have scalePos (index : ℕ) : 0 < scales index := by dsimp [scales]; positivity
  have scaleLt (index : ℕ) : scales index < radius := by
    have inverseLe : 1 / ((index : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) index])
    exact (mul_le_of_le_one_right (half_pos radiusPos).le inverseLe).trans_lt (half_lt_self radiusPos)
  have shrinks : Tendsto scales atTop (𝓝 0) := by
    simpa [scales] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (radius / 2)
  have sample (index : ℕ) (point : Vec dim) (member : point ∈ ball center radius)
      (shift : Vec dim) (small : ‖shift‖ < 1) : point - scales index • shift ∈ ball center cutoff.rIn := by
    have gap : dist (point - scales index • shift) point ≤ scales index := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (scalePos index)]
      exact mul_le_of_le_one_right (scalePos index).le small.le
    change dist (point - scales index • shift) center < 1 / 4
    exact (dist_triangle _ point center).trans_lt (by linarith [mem_ball.mp member, scaleLt index])
  let mollify {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
      (field : Vec dim → Target) (index : ℕ) := average (scales index) (localized cutoff field)
  have prepare {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]
      {field : Vec dim → Target} {order : ℕ} (low : order ≤ 1)
      (jets : HolderJetBound (PhysicalSchauderAtlas.ball dim 2) order (1 / 8) bound field) :
      (∀ index, ContDiff ℝ ∞ (mollify field index)) ∧
      (∀ index, HolderJetBound (ball center radius) order (1 / 8) bound (mollify field index)) ∧
      TendstoUniformlyOn (mollify field) field atTop (ball center radius) := by
    have regular := regular_localized cutoff field isOpen_ball cutoffInside jets.regular
    have compact := compact_localized cutoff field
    refine ⟨fun index => smooth_average (scalePos index).ne' regular.continuous, ?_, ?_⟩
    · intro index
      apply InteriorMollifierHolder.sampled_holder low (scalePos index).ne' jets regular compact
      intro point member shift small
      have inside := sample index point member shift small
      exact ⟨innerInside inside, localized_agrees cutoff field inside⟩
    · have uniform := InteriorMollifierBounds.uniform_limit (compact.uniformContinuous_of_continuous regular.continuous) shrinks
      exact uniform.tendstoUniformlyOn.congr_right fun point member =>
        (localized_agrees cutoff field (ballInside (ball_subset_closedBall member))).eq_of_nhds
  obtain ⟨principalSmooth, principalBound, principalLimit⟩ := prepare (by decide : 1 ≤ 1)
    (Glue.divergence_first_jet_holder_mono principalJets coeffLe)
  obtain ⟨potentialSmooth, potentialBound, potentialLimit⟩ := prepare (by decide : 0 ≤ 1)
    (Glue.divergence_first_jet_holder_mono potentialJets coeffLe)
  obtain ⟨loadSmooth, loadControl, loadLimit⟩ := prepare (by decide : 0 ≤ 1)
    (Glue.divergence_first_jet_holder_mono loadJets loadLe)
  let data (index : ℕ) : SmoothData dim := ⟨mollify coeff.principal index, mollify coeff.potential index,
    mollify load index, principalSmooth index, potentialSmooth index, loadSmooth index⟩
  refine ⟨radius, lower, bound, data, radiusPos, lowerPos, ballInside.trans innerInside, absorb,
    ⟨?_, principalLimit, potentialLimit, loadLimit⟩⟩
  intro index
  have principalContinuous := (regular_localized cutoff coeff.principal isOpen_ball cutoffInside principalJets.regular).continuous
  have formControl (point : Vec dim) (member : point ∈ ball center radius) :=
    InteriorMollifierEllipticity.sampled_form_control principalContinuous (scale := scales index) (lower := lower) point
      (by
        intro shift small first second
        have inside := sample index point member shift small
        rw [(localized_agrees cutoff coeff.principal inside).eq_of_nhds]
        exact coeff.symmetric _ (innerInside inside) first second)
      (by
        intro shift small direction
        have inside := sample index point member shift small
        rw [(localized_agrees cutoff coeff.principal inside).eq_of_nhds]
        exact (elliptic _ (innerInside inside) direction).1)
  exact ⟨fun point member => (formControl point member).1, fun point member => (formControl point member).2,
    principalBound index, potentialBound index, loadControl index⟩

end Cartan.Proof
