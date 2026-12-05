import Cartan.Lib.SheetJetConvergence

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SheetJetConvergence

variable {Index Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base] [CompleteSpace Base]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]

private theorem inverse_regular {change : OpenPartialHomeomorph Base Target} {point : Target}
    (inside : point ∈ change.target) (smooth : ContDiffAt ℝ ∞ change (change.symm point))
    (invertible : (fderiv ℝ change (change.symm point)).IsInvertible) :
    ContDiffAt ℝ ∞ change.symm point ∧
      fderiv ℝ change.symm =ᶠ[𝓝 point] ContinuousLinearMap.inverse ∘ fderiv ℝ change ∘ change.symm := by
  obtain ⟨linear, eqLinear⟩ := invertible
  have derivative : HasFDerivAt change (linear : Base →L[ℝ] Target) (change.symm point) :=
    eqLinear.symm ▸ (smooth.differentiableAt (by simp)).hasFDerivAt
  refine ⟨change.contDiffAt_symm inside derivative smooth, ?_⟩
  have regular : ∀ᶠ base in 𝓝 (change.symm point), DifferentiableAt ℝ change base :=
    ((smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ hs => hs.differentiableAt (by simp))
  have invNear : ∀ᶠ base in 𝓝 (change.symm point), (fderiv ℝ change base).IsInvertible :=
    (smooth.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.eventually
      (show (fderiv ℝ change (change.symm point)).IsInvertible from ⟨linear, eqLinear⟩).eventually_nhds
  have back := change.continuousAt_symm inside
  filter_upwards [change.open_target.mem_nhds inside, back.tendsto.eventually regular,
    back.tendsto.eventually invNear] with query hq diff inv
  obtain ⟨equiv, heq⟩ := inv
  have df : HasFDerivAt change (equiv : Base →L[ℝ] Target) (change.symm query) :=
    heq.symm ▸ diff.hasFDerivAt
  simp only [Function.comp_apply, ← heq, ContinuousLinearMap.inverse_equiv]
  exact (change.hasFDerivAt_symm hq df).fderiv

theorem jetsThrough_local_inverses {along : Filter Index}
    {changes : Index → OpenPartialHomeomorph Base Target} {limit : OpenPartialHomeomorph Base Target}
    {samples : Index → Target} {point : Target} (inside : point ∈ limit.target)
    (smooth : ContDiffAt ℝ ∞ limit (limit.symm point))
    (invertible : (fderiv ℝ limit (limit.symm point)).IsInvertible)
    (late : ∀ᶠ index in along, samples index ∈ (changes index).target ∧
      ContDiffAt ℝ ∞ (changes index) ((changes index).symm (samples index)))
    (values : Tendsto (fun index => (changes index).symm (samples index)) along (𝓝 (limit.symm point)))
    (forward : ∀ order, JetsThrough along order (fun index => ⇑(changes index))
      (fun index => (changes index).symm (samples index)) limit (limit.symm point)) :
    ∀ order, JetsThrough along order (fun index => ⇑(changes index).symm) samples limit.symm point := by
  have derivatives := (forward 1).fderiv.values
  have lateInv := derivatives.eventually invertible.eventually_nhds
  have regular := inverse_regular inside smooth invertible
  have lateRegular := (late.and lateInv).mono fun _ data => inverse_regular data.1.1 data.1.2 data.2
  intro order
  induction order with
  | zero => exact jetsThrough_zero values
  | succ order induction =>
    apply JetsThrough.of_fderiv values
    have insideJets := ((forward (order + 1)).fderiv).comp induction (lateRegular.mono fun _ h => h.1)
      (late.mono fun _ h => h.2.fderiv_right (m := ∞) (by simp)) regular.1
      (smooth.fderiv_right (m := ∞) (by simp))
    have inverseSmooth : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ limit (limit.symm point)) :=
      invertible.contDiffAt_map_inverse
    have outerJets := jetsThrough_fixed (order := order) inverseSmooth insideJets.values
    have composite := JetsThrough.comp (inner := fun index => fderiv ℝ (changes index) ∘ (changes index).symm)
      (innerLimit := fderiv ℝ limit ∘ limit.symm) (samples := samples) (point := point) outerJets insideJets
      ((late.and lateRegular).mono fun _ h => (h.1.2.fderiv_right (m := ∞) (by simp)).comp _ h.2.1)
      (lateInv.mono fun _ inv => inv.contDiffAt_map_inverse)
      ((smooth.fderiv_right (m := ∞) (by simp)).comp _ regular.1) inverseSmooth
    exact composite.congr_germs (lateRegular.mono fun _ h => h.2.symm) regular.2.symm

end Cartan.SheetJetConvergence
