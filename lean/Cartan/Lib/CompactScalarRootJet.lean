import Mathlib

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff

namespace Cartan.CompactScalarRootJet

variable {Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def slope (linear : (Base × ℝ) →L[ℝ] ℝ) : Base →L[ℝ] ℝ :=
  (-(linear (0, 1))⁻¹) • (linear.comp (ContinuousLinearMap.inl ℝ Base ℝ))

private theorem slope_continuousAt {linear : (Base × ℝ) →L[ℝ] ℝ} (transverse : linear (0, 1) ≠ 0) :
    ContinuousAt slope linear :=
  ((continuousAt_id.clm_apply continuousAt_const).inv₀ transverse).neg.smul
    (continuousAt_id.clm_comp continuousAt_const)

theorem uniform_slope {carrier : Set (Base × ℝ)} (compact : IsCompact carrier)
    {distance : Base × ℝ → ℝ} {foot : Base × ℝ → Target}
    (regular : ∀ point ∈ carrier, ContDiffAt ℝ ∞ distance point ∧ ContDiffAt ℝ ∞ foot point)
    {lower tolerance : ℝ} (positive : 0 < lower) (margin : 0 < tolerance) :
    ∃ radius > 0, ∀ center ∈ carrier, ∀ shift : ℝ, |shift| ≤ radius →
      ∀ error : Target →L[ℝ] ℝ, ‖error‖ < radius →
      let original := fderiv ℝ distance center
      let next := center + (0, shift)
      let perturbed := fderiv ℝ distance next - error.comp (fderiv ℝ foot next)
      lower ≤ |original (0, 1)| → perturbed (0, 1) ≠ 0 ∧ ‖slope perturbed - slope original‖ < tolerance := by
  let Input := (Base × ℝ) × (ℝ × (Target →L[ℝ] ℝ))
  let original := fun arg : Input => fderiv ℝ distance arg.1
  let next := fun arg : Input => arg.1 + (0, arg.2.1)
  let perturbed := fun arg : Input => fderiv ℝ distance (next arg) - arg.2.2.comp (fderiv ℝ foot (next arg))
  let good : Set Input := {arg | lower ≤ |original arg (0, 1)| →
    perturbed arg (0, 1) ≠ 0 ∧ ‖slope (perturbed arg) - slope (original arg)‖ < tolerance}
  have uniform : good ∈ (𝓝ˢ carrier) ×ˢ 𝓝 (0 : ℝ × (Target →L[ℝ] ℝ)) := by
    apply compact.mem_nhdsSet_prod_of_forall
    intro point member
    rw [← nhds_prod_eq]
    let origin : Input := (point, 0)
    have atZero : next origin = point := by simp [next, origin]
    have same : perturbed origin = original origin := by simp only [perturbed, atZero, origin, original]; simp
    have orgC : ContinuousAt original origin := (regular point member).1.continuousAt_fderiv (by simp) |>.comp continuousAt_fst
    have targetC : ContinuousAt next origin := continuousAt_fst.add (continuousAt_const.prodMk (continuousAt_fst.comp continuousAt_snd))
    have distC : ContinuousAt (fderiv ℝ distance) (next origin) := atZero.symm ▸ (regular point member).1.continuousAt_fderiv (by simp)
    have footC : ContinuousAt (fderiv ℝ foot) (next origin) := atZero.symm ▸ (regular point member).2.continuousAt_fderiv (by simp)
    have newC : ContinuousAt perturbed origin := (distC.comp targetC).sub
      ((continuousAt_snd.comp continuousAt_snd).clm_comp (footC.comp targetC))
    have valueC := orgC.clm_apply (continuousAt_const (y := ((0, 1) : Base × ℝ)))
    by_cases transverse : original origin (0, 1) = 0
    · apply (valueC.abs.eventually_lt_const (show |original origin (0, 1)| < lower by simpa [transverse])).mono
      exact fun arg small bound => (not_le.mpr small bound).elim
    · have nonzero : perturbed origin (0, 1) ≠ 0 := same.symm ▸ transverse
      have nz := (newC.clm_apply (continuousAt_const (y := ((0, 1) : Base × ℝ)))).eventually_ne nonzero
      have difference := (((slope_continuousAt nonzero).comp newC).sub ((slope_continuousAt transverse).comp orgC)).norm
      have close := difference.eventually_lt_const (show ‖slope (perturbed origin) - slope (original origin)‖ < tolerance by simpa [same])
      exact (nz.and close).mono fun _ both _ => both
  obtain ⟨left, leftNear, right, rightNear, contained⟩ := Filter.mem_prod_iff.mp uniform
  obtain ⟨size, sizePos, ball⟩ := Metric.mem_nhds_iff.mp rightNear
  refine ⟨size / 2, half_pos sizePos, ?_⟩
  intro center member shift small error short
  apply contained (show (center, shift, error) ∈ left ×ˢ right from ⟨subset_of_mem_nhdsSet leftNear member, ball ?_⟩)
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  exact ⟨small.trans_lt (half_lt_self sizePos), short.trans (half_lt_self sizePos)⟩

theorem smooth_first_jet [CompleteSpace Base] {height : Base → ℝ} {center : Base} {equation : Base × ℝ → ℝ}
    (smooth : ContDiffAt ℝ ∞ equation (center, height center)) (continuous : ContinuousAt height center)
    (level : ∀ᶠ site in 𝓝 center, equation (site, height site) = 0)
    (transverse : fderiv ℝ equation (center, height center) (0, 1) ≠ 0) :
    ContDiffAt ℝ ∞ height center ∧ fderiv ℝ height center = slope (fderiv ℝ equation (center, height center)) := by
  let linear := fderiv ℝ equation (center, height center)
  let vertical := linear.comp (ContinuousLinearMap.inr ℝ Base ℝ)
  have along : HasFDerivAt (fun value => equation (center, value)) vertical (height center) :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have nz : deriv (fun value => equation (center, value)) (height center) ≠ 0 := by
    rw [along.hasDerivAt.deriv]; exact transverse
  have invertible : vertical.IsInvertible := ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv nz).unique along⟩
  have branch : ContDiffAt ℝ ∞ height center := by
    apply (smooth.contDiffAt_implicitFunction (by simp) invertible).congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.prodMk continuous).tendsto.eventually
      (smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible), level] with site unique hit
    exact (unique.mp (hit.trans level.self_of_nhds.symm)).symm
  refine ⟨branch, ContinuousLinearMap.ext fun vector => ?_⟩
  have chain := (smooth.differentiableAt (by simp)).hasFDerivAt.comp center
    ((hasFDerivAt_id center).prodMk (branch.differentiableAt (by simp)).hasFDerivAt)
  have eqn := congrArg (fun derivation : Base →L[ℝ] ℝ => derivation vector)
    (chain.unique ((hasFDerivAt_const 0 center).congr_of_eventuallyEq level))
  change linear (vector, fderiv ℝ height center vector) = 0 at eqn
  have split : (vector, fderiv ℝ height center vector) = (vector, (0 : ℝ)) + fderiv ℝ height center vector • (0, 1) := by simp
  rw [split, map_add, map_smul, smul_eq_mul] at eqn
  change fderiv ℝ height center vector = -(linear (0, 1))⁻¹ * linear (vector, 0)
  field_simp [show linear (0, 1) ≠ 0 from transverse]
  linarith only [eqn]

end Cartan.CompactScalarRootJet
