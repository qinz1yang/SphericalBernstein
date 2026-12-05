import Mathlib

noncomputable section

open Filter Asymptotics
open scoped Topology ContDiff

namespace Cartan.Polar

variable {Ambient Section : Type*} [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient]
  [NormedAddCommGroup Section] [NormedSpace ℝ Section]

theorem hasFDerivAt_zero_comp_of_isBigO {representative : Ambient → Section}
    {field : Section → ℝ} {point : Ambient}
    (hfield : HasFDerivAt field (0 : Section →L[ℝ] ℝ) (representative point))
    (hcont : ContinuousAt representative point)
    (hbound : (fun other => representative other - representative point) =O[𝓝 point]
      (fun other => other - point)) :
    HasFDerivAt (field ∘ representative) (0 : Ambient →L[ℝ] ℝ) point := by
  rw [hasFDerivAt_iff_isLittleO] at hfield ⊢
  simp only [zero_apply, sub_zero] at hfield ⊢
  exact (hfield.comp_tendsto hcont.tendsto).trans_isBigO hbound

theorem contDiff_comp_of_invariant_differentials {index : Type*} [Fintype index]
    (representative : Ambient → Section) (hcont : Continuous representative)
    (hbound : ∀ point, (fun other => representative other - representative point) =O[𝓝 point]
      (fun other => other - point))
    (generator : index → Section → ℝ) (hgen : ∀ entry, ContDiff ℝ ∞ (generator entry))
    (hlift : ∀ entry, ContDiff ℝ ∞ (generator entry ∘ representative))
    (admissible : (Section → ℝ) → Prop)
    (hcontinuous : ∀ field, admissible field → Continuous field)
    (hdifferential : ∀ field, admissible field → ∃ coefficient : index → Section → ℝ,
      (∀ entry, admissible (coefficient entry)) ∧ ∀ base, HasFDerivAt field
        (∑ entry, coefficient entry base • fderiv ℝ (generator entry) base) base)
    {field : Section → ℝ} (hfield : admissible field) :
    ContDiff ℝ ∞ (field ∘ representative) := by
  classical
  apply contDiff_infty.mpr
  intro order
  induction order generalizing field with
  | zero => exact contDiff_zero.mpr ((hcontinuous field hfield).comp hcont)
  | succ order ih =>
    obtain ⟨coef, hcoef, hder⟩ := hdifferential field hfield
    let derivative := fun point : Ambient => ∑ entry,
      coef entry (representative point) • fderiv ℝ (generator entry ∘ representative) point
    have hd (point : Ambient) : HasFDerivAt (field ∘ representative) (derivative point) point := by
      let weight := fun entry => coef entry (representative point)
      have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun entry _ =>
        (((hgen entry).differentiable (by simp) (representative point)).hasFDerivAt.const_smul
          (weight entry)))
      have ha := HasFDerivAt.fun_sum (u := Finset.univ) (fun entry _ =>
        (((hlift entry).differentiable (by simp) point).hasFDerivAt.const_smul (weight entry)))
      have hz := (hder (representative point)).sub hs
      simp only [weight, sub_self] at hz
      have htotal := (hasFDerivAt_zero_comp_of_isBigO hz hcont.continuousAt (hbound point)).fun_add ha
      simpa [derivative, Function.comp_def, weight] using htotal
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun point => (hd point).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (field ∘ representative) = derivative from funext fun point => (hd point).fderiv]
    apply ContDiff.sum
    intro entry _
    exact (ih (hcoef entry)).smul ((hlift entry).fderiv_right (m := order) (by simp))

end Cartan.Polar
