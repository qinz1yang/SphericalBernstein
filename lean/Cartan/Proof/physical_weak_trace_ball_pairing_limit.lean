import Cartan.Spec.physical_weak_trace_ball_pairing_limit
import Cartan.Lib.ClassicalDivergenceMoser

noncomputable section

open MeasureTheory Filter Metric
open scoped Topology

namespace Cartan.Proof

private theorem traceInnerToLp {Site Space : Type*} [MeasurableSpace Site]
    [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] {measure : Measure Site}
    {first second : Site → Space} (firstLp : MemLp first 2 measure)
    (secondLp : MemLp second 2 measure) :
    inner ℝ (firstLp.toLp first) (secondLp.toLp second) =
      ∫ point, inner ℝ (first point) (second point) ∂measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [firstLp.coeFn_toLp, secondLp.coeFn_toLp] with point firstEq secondEq
  rw [firstEq, secondEq]

private theorem traceTestLimit {Site Space : Type*} [MeasurableSpace Site]
    [NormedAddCommGroup Space] [InnerProductSpace ℝ Space] {measure : Measure Site}
    {sequence : ℕ → Site → Space} {limit test : Site → Space} {energy : ℕ → ℝ}
    (seqLp : ∀ index, MemLp (sequence index) 2 measure) (limitLp : MemLp limit 2 measure)
    (testLp : MemLp test 2 measure) (vanishes : Tendsto energy atTop (𝓝 0))
    (bounds : ∀ index, (∫ point, ‖sequence index point - limit point‖ ^ 2 ∂measure) ≤ energy index) :
    Tendsto (fun index => ∫ point, inner ℝ (sequence index point) (test point) ∂measure)
      atTop (𝓝 (∫ point, inner ℝ (limit point) (test point) ∂measure)) := by
  have strong : Tendsto (fun index => (seqLp index).toLp (sequence index)) atTop
      (𝓝 (limitLp.toLp limit)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have sqBound (index : ℕ) : dist ((seqLp index).toLp _) (limitLp.toLp _) ^ 2 ≤ energy index := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub, traceInnerToLp]
      simpa only [real_inner_self_eq_norm_sq, Pi.sub_apply] using bounds index
    have sqLimit := squeeze_zero (fun index => sq_nonneg _) sqBound vanishes
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using sqLimit.sqrt
  simpa only [traceInnerToLp] using
    strong.inner (𝕜 := ℝ) (tendsto_const_nhds (x := testLp.toLp test))

private theorem traceBallLp {dim : ℕ} {Space : Type*} [NormedAddCommGroup Space]
    {field : Vec dim → Space} (reg : ContinuousOn field (PhysicalSchauderAtlas.ball dim 3)) :
    MemLp field 2 (volume.restrict (PhysicalSchauderAtlas.ball dim 2)) := by
  have regClosed : ContinuousOn field (closedBall (0 : Vec dim) 2) :=
    reg.mono (closedBall_subset_ball (by norm_num))
  apply (memLp_norm_iff ((regClosed.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball)).mp
  exact DivergenceJets.memLp_on_ball_of_continuousOn_closedBall regClosed.norm

private theorem traceGradientContinuous {dim : ℕ} {field : Vec dim → ℝ}
    (reg : ContDiffOn ℝ 1 field (PhysicalSchauderAtlas.ball dim 3)) :
    ContinuousOn (gradient field) (PhysicalSchauderAtlas.ball dim 3) :=
  (InnerProductSpace.toDual ℝ (Vec dim)).symm.continuous.comp_continuousOn
    (reg.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)

theorem physical_weak_trace_ball_pairing_limit : Cartan.Spec.physical_weak_trace_ball_pairing_limit := by
  intro dim coeff load value derivative sequence regular weak converges loadLimit probe test
  let measure := volume.restrict (PhysicalSchauderAtlas.ball dim 2)
  have onBall : ∀ᵐ point ∂measure, point ∈ PhysicalSchauderAtlas.ball dim 2 :=
    ae_restrict_mem measurableSet_ball
  let energy := fun index => ∫ point, (sequence index point - value point) ^ 2 +
    ‖gradient (sequence index) point - derivative point‖ ^ 2 ∂measure
  have seqValue (index : ℕ) := traceBallLp (regular index).continuousOn
  have seqGrad (index : ℕ) := traceBallLp (traceGradientContinuous (regular index))
  have probeReg : ContDiffOn ℝ 1 probe (PhysicalSchauderAtlas.ball dim 3) :=
    (test.1.of_le (by norm_num)).contDiffOn
  have probeGrad := traceGradientContinuous probeReg
  have smaller : PhysicalSchauderAtlas.ball dim 2 ⊆ PhysicalSchauderAtlas.ball dim 3 :=
    ball_subset_ball (by norm_num)
  obtain ⟨bound, principalBound, potentialBound, _⟩ := coeff.regular
  let gradTest := fun point => coeff.principal point (gradient probe point)
  let valueTest := fun point => coeff.potential point * probe point
  have gradTestLp : MemLp gradTest 2 measure := by
    apply (traceBallLp probeGrad).of_le_mul (c := bound)
      ((principalBound.regular.continuousOn.clm_apply (probeGrad.mono smaller)).aestronglyMeasurable
        measurableSet_ball)
    filter_upwards [onBall] with point member
    exact ((coeff.principal point).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_iteratedFDeriv_zero] using principalBound.bounded 0 (by decide) point member)
      (norm_nonneg _))
  have valueTestLp : MemLp valueTest 2 measure := by
    apply (traceBallLp probeReg.continuousOn).of_le_mul (c := bound)
      ((potentialBound.regular.continuousOn.mul test.1.continuous.continuousOn).aestronglyMeasurable
        measurableSet_ball)
    filter_upwards [onBall] with point member
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [norm_iteratedFDeriv_zero] using potentialBound.bounded 0 le_rfl point member)
      (norm_nonneg _)
  have gradLimit := traceTestLimit seqGrad weak.derivativeMemLp gradTestLp
    (energy := energy) converges.2 (by
      intro index
      apply integral_mono (memLp_two_iff_integrable_sq_norm
        ((seqGrad index).sub weak.derivativeMemLp).aestronglyMeasurable |>.mp
        ((seqGrad index).sub weak.derivativeMemLp)) (converges.1 index)
      exact fun point => le_add_of_nonneg_left (sq_nonneg _))
  have valueLimit := traceTestLimit seqValue weak.valueMemLp valueTestLp
    (energy := energy) converges.2 (by
      intro index
      simp only [Real.norm_eq_abs, sq_abs]
      apply integral_mono ((seqValue index).sub weak.valueMemLp).integrable_sq (converges.1 index)
      exact fun point => le_add_of_nonneg_right (sq_nonneg _))
  have pairing {field : Vec dim → ℝ} {grad : Vec dim → Vec dim}
      (fieldLp : MemLp field 2 measure) (gradLp : MemLp grad 2 measure) :
      (∫ point, inner ℝ (coeff.principal point (grad point)) (gradient probe point) +
        coeff.potential point * field point * probe point ∂measure) =
      (∫ point, inner ℝ (grad point) (gradTest point) ∂measure) +
        ∫ point, inner ℝ (field point) (valueTest point) ∂measure := by
    have principalInt : Integrable (fun point => inner ℝ (grad point) (gradTest point)) measure :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 gradLp gradTestLp)
    have potentialInt : Integrable (fun point => inner ℝ (field point) (valueTest point)) measure :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 fieldLp valueTestLp)
    rw [← integral_add principalInt potentialInt]
    apply integral_congr_ae
    filter_upwards [onBall] with point member
    dsimp only [gradTest, valueTest]
    rw [coeff.symmetric point member, Real.inner_apply]
    ring
  have seqPairing (index : ℕ) : coeff.action (sequence index) probe = _ :=
    pairing (seqValue index) (seqGrad index)
  rw [pairing weak.valueMemLp weak.derivativeMemLp]
  apply tendsto_nhds_unique (gradLimit.add valueLimit)
  simpa only [seqPairing] using loadLimit probe test

end Cartan.Proof
