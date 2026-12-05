import Cartan.Lib.PhysicalParallelGramLaw

noncomputable section

open Set Metric

namespace Cartan.PhysicalDistanceUniformGauge

open PhysicalDistanceMassForms

private theorem compact_curvatures (size : ℕ) :
    IsCompact {curv : Coords size | fiberPotential curv ≤ 4393} := by
  have continuousPotential : Continuous (fiberPotential (size := size)) := by
    unfold fiberPotential
    fun_prop
  apply (isCompact_Icc (a := fun _ : Fin size => (-67 : ℝ))
    (b := fun _ : Fin size => (67 : ℝ))).of_isClosed_subset (isClosed_le continuousPotential continuous_const)
  intro curv bound
  have sumBound : ∑ index, curv index ^ 2 ≤ 4393 := by
    change (size : ℝ) + _ ≤ 4393 at bound
    linarith [Nat.cast_nonneg (α := ℝ) size]
  have each (index : Fin size) : |curv index| ≤ 67 := by
    have single := Finset.single_le_sum (f := fun entry => curv entry ^ 2)
      (fun entry _ => sq_nonneg (curv entry)) (Finset.mem_univ index)
    nlinarith [single.trans sumBound, sq_abs (curv index)]
  exact ⟨fun index => (abs_le.mp (each index)).1, fun index => (abs_le.mp (each index)).2⟩

theorem gauge_margin (size : ℕ) (radius : ℝ) :
    ∃ delta > 0, ∀ (curv : Coords size) (base next : Jet size), fiberPotential curv ≤ 4393 →
      |base.1| ≤ 1 / 100000 → |next.1| ≤ 1 / 100000 → ‖base.2‖ ≤ radius → ‖next.2‖ ≤ radius →
      dist next base < delta → gaugeSquare curv base ≤ (49 / 100000 : ℝ) ^ 2 →
      gaugeSquare curv next ≤ (1 / 2000 : ℝ) ^ 2 := by
  let domain := {curv : Coords size | fiberPotential curv ≤ 4393} ×ˢ
    (closedBall (0 : ℝ) (1 / 100000) ×ˢ closedBall (0 : Slope size) radius)
  have compact : IsCompact domain := (compact_curvatures size).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let gauge := fun pair : Coords size × Jet size => gaugeSquare pair.1 pair.2
  have regular : ContinuousOn gauge domain := by
    intro pair member
    have short : |pair.2.1| ≤ 1 / 100000 := by
      simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using member.2.1
    have factors (index : Fin size) : parallelFactor pair.1 pair.2.1 index ≠ 0 :=
      (PhysicalParallelGramLaw.short_factor_pos member.1 short index).ne'
    have term (index : Fin size) : ContinuousAt (fun arg : Coords size × Jet size =>
        (arg.2.2.ofLp index / parallelFactor arg.1 arg.2.1 index) ^ 2) pair := by
      have numerator : ContinuousAt (fun arg : Coords size × Jet size => arg.2.2.ofLp index) pair := by
        fun_prop
      have denominator : ContinuousAt (fun arg : Coords size × Jet size =>
          parallelFactor arg.1 arg.2.1 index) pair := by unfold parallelFactor; fun_prop
      exact (numerator.div denominator (factors index)).pow 2
    have square : ContinuousAt (fun arg : Coords size × Jet size => parallelSlopeSquare arg.1 arg.2) pair :=
      tendsto_finsetSum _ (fun index _ => term index)
    have nonneg : 0 ≤ parallelSlopeSquare pair.1 pair.2 := Finset.sum_nonneg (fun index _ => sq_nonneg _)
    apply ContinuousAt.continuousWithinAt
    exact (square.div (continuousAt_const.add square) (by dsimp; linarith)).add
      ((continuousAt_const.mul (continuous_snd.fst.continuousAt)).pow 2)
  obtain ⟨delta, positive, control⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous regular)
    ((1 / 2000 : ℝ) ^ 2 - (49 / 100000 : ℝ) ^ 2) (by norm_num)
  refine ⟨delta, positive, ?_⟩
  intro curv base next potential baseShort nextShort baseBound nextBound close initial
  have inside (jet : Jet size) (short : |jet.1| ≤ 1 / 100000) (bound : ‖jet.2‖ ≤ radius) :
      (curv, jet) ∈ domain := ⟨potential, by simpa only [mem_closedBall, dist_zero_right,
        Real.norm_eq_abs] using short, by simpa only [mem_closedBall, dist_zero_right] using bound⟩
  have difference := control (curv, next) (inside next nextShort nextBound)
    (curv, base) (inside base baseShort baseBound) (by simpa [Prod.dist_eq] using close)
  change dist (gaugeSquare curv next) (gaugeSquare curv base) < _ at difference
  rw [Real.dist_eq] at difference
  linarith [(abs_lt.mp difference).2]

end Cartan.PhysicalDistanceUniformGauge
