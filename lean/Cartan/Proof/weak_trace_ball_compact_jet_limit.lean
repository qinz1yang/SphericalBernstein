import Cartan.Spec.weak_trace_ball_compact_jet_limit
import Cartan.Lib.InteriorHolderJetCompactness

noncomputable section

open Filter Set Metric MeasureTheory Topology
open scoped ENNReal

namespace Cartan.Proof

private theorem ae_eq_of_pointwise_limit_of_L2 {Base Target : Type*} [MeasurableSpace Base]
    [NormedAddCommGroup Target] {measure : Measure Base} {outer inner : Set Base}
    {fields : ℕ → Base → Target} {value limit : Base → Target} {subseq : ℕ → ℕ}
    (inside : inner ⊆ outer) (measurable : MeasurableSet inner) (strict : StrictMono subseq)
    (strong : Tendsto (fun index => eLpNorm (fields index - value) 2 (measure.restrict outer))
      atTop (𝓝 0))
    (pointwise : ∀ point ∈ inner,
      Tendsto (fun index => fields (subseq index) point) atTop (𝓝 (limit point))) :
    value =ᵐ[measure.restrict inner] limit := by
  have along : Tendsto (fun index => eLpNorm (fields (subseq index) - value) 2 (measure.restrict outer))
      atTop (𝓝 0) := strong.comp strict.tendsto_atTop
  have inMeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) along
  obtain ⟨further, furtherStrict, almost⟩ := inMeasure.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inside almost,
    ae_restrict_mem (μ := measure) measurable] with point converges member
  exact tendsto_nhds_unique converges ((pointwise point member).comp furtherStrict.tendsto_atTop)

open EllipticRegularity InteriorHolderJetCompactness

theorem weak_trace_ball_compact_jet_limit : Cartan.Spec.weak_trace_ball_compact_jet_limit := by
  intro dim center radius constant fields value derivative positive control pairLimit
  let quarter := ball center (radius / 4)
  let carrier := closedBall center (radius / 4)
  let half := ball center (radius / 2)
  have inCarrier : quarter ⊆ carrier := ball_subset_closedBall
  have inHalf : carrier ⊆ half := closedBall_subset_ball (by linarith : radius / 4 < radius / 2)
  have inOuter : quarter ⊆ ball center radius := ball_subset_ball (by linarith : radius / 4 ≤ radius)
  have nonnegative : 0 ≤ constant := (norm_nonneg _).trans
    ((control 0).bounded 0 (by decide) center (mem_ball_self (by linarith)))
  obtain ⟨subseq, limit, strict, continuous, uniform⟩ := exists_uniform_jet_subsequence
    (by norm_num : (0 : ℝ) < 1 / 8) nonnegative isOpen_ball (convex_ball center (radius / 2))
    (isCompact_closedBall center (radius / 4)) inHalf control
  have onQuarter (index : ℕ) : HolderJetBound quarter 2 (1 / 8) constant (fields (subseq index)) := by
    have smaller := inCarrier.trans inHalf
    have estimate := control (subseq index)
    exact ⟨estimate.regular.mono smaller,
      fun order leTwo point member => estimate.bounded order leTwo point (smaller member),
      fun left leftIn right rightIn => estimate.holder left (smaller leftIn) right (smaller rightIn)⟩
  have uniformQuarter := uniform.mono inCarrier
  obtain ⟨jetBound, slopeEq⟩ := holder_bound_of_uniform_jets isOpen_ball onQuarter
    (continuous.mono inCarrier) uniformQuarter
  have firstPair : TendstoUniformlyOn
      (fun index point => (fields (subseq index) point, fderiv ℝ (fields (subseq index)) point))
      (fun point => (limit point).1) atTop quarter := uniformContinuous_fst.comp_tendstoUniformlyOn uniformQuarter
  refine ⟨fun point => (limit point).1.1, constant, jetBound, ?_, ?_⟩
  · apply ae_eq_of_pointwise_limit_of_L2 inOuter isOpen_ball.measurableSet strict pairLimit.valueLimit
    intro point member
    exact (uniformContinuous_fst.comp_tendstoUniformlyOn firstPair).tendsto_at member
  · apply ae_eq_of_pointwise_limit_of_L2 inOuter isOpen_ball.measurableSet strict pairLimit.derivativeLimit
    intro point member
    unfold gradient
    rw [slopeEq member]
    exact ((InnerProductSpace.toDual ℝ (Vec dim)).symm.continuous.tendsto _).comp
      ((uniformContinuous_snd.comp_tendstoUniformlyOn firstPair).tendsto_at member)

end Cartan.Proof
