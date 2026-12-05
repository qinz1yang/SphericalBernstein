import Mathlib

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace Cartan.RegularLevel

theorem second_deriv_nonpos {field : ℝ → ℝ} {base : ℝ} (maximum : IsLocalMax field base)
    (cont : ContinuousAt field base) : deriv (deriv field) base ≤ 0 := by
  by_contra! positive
  have minimum := isLocalMin_of_deriv_deriv_pos positive maximum.deriv_eq_zero cont
  have constant : field =ᶠ[𝓝 base] fun _ => field base := by
    filter_upwards [maximum, minimum] with point high low using le_antisymm high low
  have flat : deriv field =ᶠ[𝓝 base] fun _ => 0 := by
    filter_upwards [constant.deriv] with value hv using (by simpa only [deriv_const] using hv)
  have hz : deriv (deriv field) base = 0 := by simpa only [deriv_const] using flat.deriv_eq
  linarith

theorem exists_tangent_curve {space target : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    [NormedAddCommGroup target] [NormedSpace ℝ target] [FiniteDimensional ℝ target]
    {field : space → target} {point velocity : space} (smooth : ContDiffAt ℝ 2 field point)
    (regular : Function.Surjective (fderiv ℝ field point)) (tangent : fderiv ℝ field point velocity = 0) :
    ∃ curve : ℝ → space, curve 0 = point ∧ HasDerivAt curve velocity 0 ∧ ContDiffAt ℝ 2 curve 0 ∧
      ∀ᶠ time in 𝓝 0, field (curve time) = field point := by
  obtain ⟨liftMap, hlift⟩ := (fderiv ℝ field point).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr regular)
  let slide := ((fst ℝ ℝ target).smulRight velocity) + liftMap.comp (snd ℝ ℝ target)
  let test := fun arg : ℝ × target => field (point + slide arg)
  have zero : point + slide 0 = point := by simp
  have hds : HasFDerivAt field (fderiv ℝ field point) (point + slide 0) := by rw [zero]; exact (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have hd := hds.comp (0 : ℝ × target) (slide.hasFDerivAt.const_add point)
  have der : fderiv ℝ test 0 = (fderiv ℝ field point).comp slide := hd.fderiv
  have cds : ContDiffAt ℝ 2 field (point + slide 0) := by rwa [zero]
  have shift : ContDiffAt ℝ 2 (fun arg : ℝ × target => point + slide arg) 0 := contDiffAt_const.add slide.contDiff.contDiffAt
  have cd : ContDiffAt ℝ 2 test 0 := cds.comp (0 : ℝ × target) shift
  have reg : (fderiv ℝ test 0 ∘L inr ℝ ℝ target) = .id ℝ target := by
    rw [der, ← hlift]
    ext value
    simp [slide]
  have ker : fderiv ℝ test 0 ∘L inl ℝ ℝ target = 0 := by
    rw [der]
    ext value
    simp [slide, tangent]
  have inv : (fderiv ℝ test 0 ∘L inr ℝ ℝ target).IsInvertible := by
    rw [reg]; exact ⟨ContinuousLinearEquiv.refl ℝ target, rfl⟩
  let correction := cd.implicitFunction (by norm_num) inv
  have cbase : correction 0 = 0 := cd.implicitFunction_apply_self (by norm_num) inv
  have cder : HasDerivAt correction 0 0 := by
    have hc := (cd.hasStrictFDerivAt_implicitFunction (by norm_num) inv).hasFDerivAt.hasDerivAt
    simpa [ker, correction] using hc
  have csm : ContDiffAt ℝ 2 correction 0 := cd.contDiffAt_implicitFunction (by norm_num) inv
  let curve := fun time : ℝ => point + slide (time, correction time)
  have cs : ContDiffAt ℝ 2 curve 0 := contDiffAt_const.add
    (slide.contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk csm))
  refine ⟨curve, by simp [curve, cbase, slide], ?_, cs, ?_⟩
  · have hc := (slide.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id 0).prodMk cder)).const_add point
    simpa [curve, slide, Function.comp_def] using hc
  · simpa [curve, correction, test] using cd.eventually_apply_implicitFunction (by norm_num) inv

end Cartan.RegularLevel
