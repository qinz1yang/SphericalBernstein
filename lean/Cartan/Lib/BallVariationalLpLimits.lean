import Cartan.Lib.BallWeakPairTests
import Cartan.Lib.VariationalReplacementStability

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Cartan.BallVariationalLpLimits

open BallDirichletTestEnergy BallWeakPairTests WeakTraceBallApproximation

variable {dim : ℕ} {domain : Set (Vec dim)}

theorem classes_of_uniform {target : Type*} [NormedAddCommGroup target]
    {power : ENNReal} [Fact (1 ≤ power)] (measurable : MeasurableSet domain)
    [IsFiniteMeasure (volume.restrict domain)] {functions : ℕ → Vec dim → target} {limit : Vec dim → target}
    {bound : ℝ} (smooth : ∀ index, ContinuousOn (functions index) domain)
    (bounded : ∀ index point, point ∈ domain → ‖functions index point‖ ≤ bound)
    (uniform : TendstoUniformlyOn functions limit atTop domain) :
    ∃ (classes : ℕ → Lp target power (volume.restrict domain)) (limitClass : Lp target power (volume.restrict domain)),
      (∀ index, classes index =ᵐ[volume.restrict domain] functions index) ∧
      limitClass =ᵐ[volume.restrict domain] limit ∧ Tendsto classes atTop (𝓝 limitClass) := by
  have members (index : ℕ) : MemLp (functions index) power (volume.restrict domain) :=
    MemLp.of_bound ((smooth index).aestronglyMeasurable measurable) bound
      ((ae_restrict_mem measurable).mono fun point member => bounded index point member)
  have continuousLimit := uniform.continuousOn (Frequently.of_forall smooth)
  have member : MemLp limit power (volume.restrict domain) := by
    apply MemLp.of_bound (continuousLimit.aestronglyMeasurable measurable) bound
    filter_upwards [ae_restrict_mem measurable] with point inside
    exact le_of_tendsto' (uniform.tendsto_at inside).norm (fun index => bounded index point inside)
  exact ⟨fun index => (members index).toLp _, member.toLp _, fun index => (members index).coeFn_toLp,
    member.coeFn_toLp, VariationalReplacementStability.toLp_tendsto_of_uniformOn measurable members member uniform⟩

theorem error_norm_tendsto {space target : Type*} [MeasurableSpace space] [NormedAddCommGroup target]
    {measure : Measure space} {sequence : ℕ → Lp target 2 measure} {limitClass : Lp target 2 measure}
    {limit : space → target} (limitEq : limitClass =ᵐ[measure] limit)
    (converges : Tendsto sequence atTop (𝓝 limitClass)) :
    Tendsto (fun index => eLpNorm ((sequence index : space → target) - limit) 2 measure) atTop (𝓝 0) := by
  have difference : Tendsto (fun index => sequence index - limitClass) atTop (𝓝 0) := by
    simpa using converges.sub (tendsto_const_nhds (x := limitClass))
  have vanishes : Tendsto (fun index => ‖sequence index - limitClass‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_norm, norm_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp difference.norm
  apply vanishes.congr'
  apply Eventually.of_forall
  intro index
  change ‖sequence index - limitClass‖ₑ = _
  rw [Lp.enorm_def (sequence index - limitClass)]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub limitEq))

theorem representatives_limit {pairs : ℕ → EnergyPair domain} {pair : EnergyPair domain}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (valueEq : pair.fst =ᵐ[volume.restrict domain] value)
    (derivativeEq : pair.snd =ᵐ[volume.restrict domain] derivative)
    (converges : Tendsto pairs atTop (𝓝 pair)) :
    ∃ mass : ℝ, (∀ index, eLpNorm (pairs index).fst 2 (volume.restrict domain) ≤ ENNReal.ofReal mass) ∧
      PairLimit domain (fun index => (pairs index).fst) (fun index => (pairs index).snd) value derivative := by
  have values := ((valueMap domain).continuous.tendsto pair).comp converges
  have gradients := ((gradientMap domain).continuous.tendsto pair).comp converges
  obtain ⟨mass, bounded⟩ := values.norm.bddAbove_range
  refine ⟨mass, fun index => ?_, fun index => Lp.memLp _, fun index => Lp.memLp _,
    (Lp.memLp pair.fst).ae_eq valueEq, (Lp.memLp pair.snd).ae_eq derivativeEq,
    error_norm_tendsto valueEq values, error_norm_tendsto derivativeEq gradients⟩
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (bounded ⟨index, rfl⟩)

end Cartan.BallVariationalLpLimits
