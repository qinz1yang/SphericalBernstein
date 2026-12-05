import Mathlib

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FocalScalarGraphRegularity

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base] [CompleteSpace Base]

theorem smooth_graph {base : Base} {height : Base → ℝ} {equation : Base × ℝ → ℝ}
    (smooth : ContDiffAt ℝ 2 equation (base, height base)) (cont : ContinuousAt height base)
    (level : ∀ᶠ point in 𝓝 base, equation (point, height point) = equation (base, height base))
    (transverse : fderiv ℝ equation (base, height base) (0, 1) ≠ 0) :
    ContDiffAt ℝ 2 height base := by
  let partialMap := fderiv ℝ equation (base, height base) ∘L ContinuousLinearMap.inr ℝ Base ℝ
  have along : HasFDerivAt (fun value => equation (base, value)) partialMap (height base) :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have nz : deriv (fun value => equation (base, value)) (height base) ≠ 0 := by
    rw [along.hasDerivAt.deriv]; exact transverse
  have invertible : partialMap.IsInvertible :=
    ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  have graphCont : ContinuousAt (fun point => (point, height point)) base := continuousAt_id.prodMk cont
  apply (smooth.contDiffAt_implicitFunction (by decide) invertible).congr_of_eventuallyEq
  filter_upwards [graphCont.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by decide) invertible), level]
    with point unique equal using (unique.mp equal).symm

theorem vertical_ne_zero {Index : Type*} {along : Filter Index} [along.NeBot]
    {sample : Index → Base} {base : Base} {height : Base → ℝ} {equation : Base × ℝ → ℝ}
    (limit : Tendsto sample along (𝓝 base)) (cont : ContinuousAt height base)
    (smooth : ContDiffAt ℝ 2 equation (base, height base))
    (regular : fderiv ℝ equation (base, height base) ≠ 0)
    (level : ∀ᶠ point in 𝓝 base, equation (point, height point) = equation (base, height base))
    (interior : ∀ᶠ index in along, DifferentiableAt ℝ height (sample index))
    (bounded : ∀ velocity : Base, ∃ bound : ℝ, ∀ᶠ index in along,
      |fderiv ℝ height (sample index) velocity| ≤ bound) :
    fderiv ℝ equation (base, height base) (0, 1) ≠ 0 := by
  let graph := fun point => (point, height point)
  let differential := fun point => fderiv ℝ equation (graph point)
  have graphCont : ContinuousAt graph base := continuousAt_id.prodMk cont
  have converge := graphCont.tendsto.comp limit
  have regNear := (smooth.eventually (by decide : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hs => hs.differentiableAt (by decide)
  have zeroNear := limit.eventually (eventually_eventually_nhds.mpr level)
  have evaluated (vector : Base × ℝ) : Tendsto (fun index => differential (sample index) vector) along
      (𝓝 (differential base vector)) :=
    (((smooth.continuousAt_fderiv (by decide)).clm_apply continuousAt_const).tendsto.comp converge)
  intro zero
  apply regular
  have horiz (velocity : Base) : differential base (velocity, 0) = 0 := by
    obtain ⟨bound, boundNear⟩ := bounded velocity
    have estimate : ∀ᶠ index in along, |differential (sample index) (velocity, 0)| ≤
        |differential (sample index) (0, 1)| * bound := by
      filter_upwards [boundNear, interior, zeroNear, converge.eventually regNear] with index hb hd he hq
      let point := sample index
      have eq : (equation ∘ graph) =ᶠ[𝓝 point] fun _ => equation (base, height base) := he
      have dif := hq.hasFDerivAt.comp point ((hasFDerivAt_id point).prodMk hd.hasFDerivAt)
      have vanish := congrArg (fun derivation : Base →L[ℝ] ℝ => derivation velocity)
        (dif.unique ((hasFDerivAt_const (equation (base, height base)) point).congr_of_eventuallyEq eq))
      change differential point (velocity, fderiv ℝ height point velocity) = 0 at vanish
      have split : (velocity, fderiv ℝ height point velocity) = (velocity, 0) + fderiv ℝ height point velocity • (0, 1) := by simp
      rw [split, map_add, map_smul, smul_eq_mul] at vanish
      rw [show differential point (velocity, 0) = -(fderiv ℝ height point velocity * differential point (0, 1)) by linarith only [vanish], abs_neg, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have atBase := le_of_tendsto_of_tendsto (evaluated (velocity, 0)).abs
      ((evaluated (0, 1)).abs.mul_const bound) estimate
    change differential base (0, 1) = 0 at zero
    simpa only [zero, abs_zero, zero_mul, abs_nonpos_iff] using atBase
  apply ContinuousLinearMap.ext
  rintro ⟨velocity, vertical⟩
  change differential base (0, 1) = 0 at zero
  change differential base (velocity, vertical) = 0
  rw [show (velocity, vertical) = (velocity, 0) + vertical • (0, (1 : ℝ)) by simp,
    map_add, map_smul, horiz, zero, smul_zero, add_zero]

end Cartan.FocalScalarGraphRegularity
