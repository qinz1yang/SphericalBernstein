import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.PhysicalHessianEnergyCore

noncomputable section

open MeasureTheory
open Metric (closedBall closedBall_subset_ball isOpen_ball ball_subset_closedBall)

namespace Cartan.Proof.TraceChartRestriction

open PhysicalHessianEnergyCore
open PhysicalSchauderAtlas (ball)

variable {dim : ℕ} {center : PhysicalCenter} {atlas : CenterAtlas dim center}

abbrev pullback (patchIndex : Fin atlas.count) (field : Test dim center) :=
  field.val ∘ (atlas.patch patchIndex).chart

theorem regular (patchIndex : Fin atlas.count) (field : Test dim center)
    (point : Vec (dim + 4)) (inside : point ∈ closedBall 0 2) :
    ContDiffAt ℝ 1 (pullback patchIndex field) point := by
  have regularField : PhysicalDistanceHomotopy.SignedC2 dim center field.val := field.property
  have inner : point ∈ ball (dim + 4) 3 := closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) inside
  exact (regularField.regular.contDiffAt.of_le (by norm_num)).comp point
    (((atlas.patch patchIndex).regular.contDiffAt (isOpen_ball.mem_nhds inner)).of_le (by norm_num))

theorem component_bounds (patchIndex : Fin atlas.count) (first second : Test dim center) :
    (∫ point in ball (dim + 4) 2, ‖pullback patchIndex first point - pullback patchIndex second point‖ ^ 2) ≤
        ballEnergy 2 (pullback patchIndex (first - second)) ∧
    (∫ point in ball (dim + 4) 2, ‖gradient (pullback patchIndex first) point -
        gradient (pullback patchIndex second) point‖ ^ 2) ≤
        ballEnergy 2 (pullback patchIndex (first - second)) := by
  let valueFirst := pullback patchIndex first
  let valueSecond := pullback patchIndex second
  let firstWitness := DivergenceJets.classicalBallWitness (regular patchIndex first)
  let secondWitness := DivergenceJets.classicalBallWitness (regular patchIndex second)
  have scalarMem : MemLp (valueFirst - valueSecond) 2 (volume.restrict (ball (dim + 4) 2)) :=
    firstWitness.memLp.sub secondWitness.memLp
  have gradMem : MemLp (gradient valueFirst - gradient valueSecond) 2
      (volume.restrict (ball (dim + 4) 2)) := firstWitness.weakGrad_memLp.sub secondWitness.weakGrad_memLp
  have splitEnergy : (∫ point in ball (dim + 4) 2, ‖valueFirst point - valueSecond point‖ ^ 2) +
      (∫ point in ball (dim + 4) 2, ‖gradient valueFirst point - gradient valueSecond point‖ ^ 2) =
      ballEnergy 2 (pullback patchIndex (first - second)) := by
    have scalarInt : IntegrableOn (fun point => ‖valueFirst point - valueSecond point‖ ^ 2)
        (ball (dim + 4) 2) := scalarMem.integrable_norm_pow (p := 2) (by decide)
    have gradInt : IntegrableOn (fun point => ‖gradient valueFirst point - gradient valueSecond point‖ ^ 2)
        (ball (dim + 4) 2) := gradMem.integrable_norm_pow (p := 2) (by decide)
    rw [← integral_add scalarInt gradInt]
    apply setIntegral_congr_fun measurableSet_ball
    intro point inside
    change ‖valueFirst point - valueSecond point‖ ^ 2 + ‖gradient valueFirst point - gradient valueSecond point‖ ^ 2 =
      (valueFirst point - valueSecond point) ^ 2 + ‖gradient (valueFirst - valueSecond) point‖ ^ 2
    have gradientSub : gradient (valueFirst - valueSecond) point = gradient valueFirst point - gradient valueSecond point := by
      have firstDiff := (regular patchIndex first point (ball_subset_closedBall inside)).differentiableAt one_ne_zero
      have secondDiff := (regular patchIndex second point (ball_subset_closedBall inside)).differentiableAt one_ne_zero
      simp only [gradient, fderiv_sub firstDiff secondDiff, map_sub, valueFirst, valueSecond]
    rw [Real.norm_eq_abs, sq_abs, gradientSub]
  rw [← splitEnergy]
  exact ⟨le_add_of_nonneg_right (integral_nonneg fun point => sq_nonneg _),
    le_add_of_nonneg_left (integral_nonneg fun point => sq_nonneg _)⟩

end Cartan.Proof.TraceChartRestriction
