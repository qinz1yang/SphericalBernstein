import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder

variable {size : ℕ} {field : Point size → ℝ} {point velocity : Point size}

theorem gradDifferentiableAt_of_contDiffTwo (smooth : ContDiffAt ℝ 2 field point) :
    DifferentiableAt ℝ (grad field) point := by
  have time := (smooth.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1, 0) : Point size)))
  have partialSpace : ContDiffAt ℝ 1
      (fun pos : Point size => fderiv ℝ (fun vec => field (pos.1, vec)) pos.2) point := by
    apply ContDiffAt.fderiv (g := Prod.snd) (n := 2) _ contDiffAt_snd (by norm_num)
    exact smooth.comp _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have space : ContDiffAt ℝ 1 (fun pos : Point size => gradient (fun vec => field (pos.1, vec)) pos.2) point :=
    (InnerProductSpace.toDual ℝ (Vector size)).symm.contDiff.contDiffAt.comp _ partialSpace
  exact (time.prodMk (space.sub ((contDiffAt_snd.inner ℝ space).smul contDiffAt_snd))).differentiableAt (by norm_num)

private theorem derivPairing {left right : ℝ → Point size} {leftRate rightRate : Point size}
    {time : ℝ} (leftDeriv : HasDerivAt left leftRate time) (rightDeriv : HasDerivAt right rightRate time) :
    HasDerivAt (fun value => pairing (left value) (right value))
      (pairing leftRate (right time) + pairing (left time) rightRate) time := by
  have leftTime := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time leftDeriv
  have rightTime := (ContinuousLinearMap.fst ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time rightDeriv
  have leftSpace := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time leftDeriv
  have rightSpace := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time rightDeriv
  convert (leftTime.mul rightTime).add (leftSpace.inner ℝ rightSpace) using 1 <;>
    simp [pairing, Function.comp_def] <;> first | rfl | ring

theorem secondDerivative_alongCylinderCurve {curve : ℝ → Point size}
    (smooth : ContDiffAt ℝ 2 field point) (regular : ContDiffAt ℝ 2 curve 0)
    (base : curve 0 = point) (slope : HasDerivAt curve velocity 0)
    (sphere : ∀ᶠ time in 𝓝 0, ‖(curve time).2‖ = 1) :
    deriv (deriv (field ∘ curve)) 0 = hessian field point velocity velocity +
      pairing (grad field point) (deriv (deriv curve) 0) := by
  have sphereSq : (fun time => ‖(curve time).2‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [sphere] with time unit using by simp [unit]
  have diffCurve : ∀ᶠ time in 𝓝 0, DifferentiableAt ℝ curve time :=
    (regular.eventually (by simp)).mono fun _ localReg => localReg.differentiableAt (by norm_num)
  have tangents : ∀ᶠ time in 𝓝 0, inner ℝ (curve time).2 (deriv curve time).2 = 0 := by
    filter_upwards [diffCurve, sphereSq.deriv] with time dif flat
    have space := (ContinuousLinearMap.snd ℝ ℝ (Vector size)).hasFDerivAt.comp_hasDerivAt time dif.hasDerivAt
    have step := space.norm_sq.deriv
    change deriv (fun time => ‖(curve time).2‖ ^ 2) time = 2 * inner ℝ (curve time).2 (deriv curve time).2 at step
    rw [flat, deriv_const] at step
    linarith
  have tanAt : inner ℝ point.2 velocity.2 = 0 := by
    simpa [base, slope.deriv] using tangents.self_of_nhds
  have fixed : tangent point velocity = velocity := by simp [tangent, tanAt]
  have tends : Tendsto curve (𝓝 0) (𝓝 point) := base ▸ slope.continuousAt
  have fieldDiff := tends.eventually ((smooth.eventually (by simp)).mono fun _ localReg =>
    localReg.differentiableAt (by norm_num))
  have first : deriv (field ∘ curve) =ᶠ[𝓝 0] fun time => pairing (grad field (curve time)) (deriv curve time) := by
    filter_upwards [tangents, diffCurve, fieldDiff] with time tan dcurve dfield
    rw [pairing_grad_apply dfield _ tan]
    exact (dfield.hasFDerivAt.comp_hasDerivAt time dcurve.hasDerivAt).deriv
  have gradDeriv := (gradDifferentiableAt_of_contDiffTwo smooth).hasFDerivAt.comp_hasDerivAt_of_eq 0 slope base.symm
  have velDeriv := ((regular.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have product := (derivPairing gradDeriv velDeriv).deriv
  rw [first.deriv_eq]
  simpa only [Function.comp_apply, base, slope.deriv, hessian, fixed] using product

end Cartan.AngularCylinder
