import Mathlib

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.ScalarMonotoneDiskBranch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vertical_deriv {field : E × ℝ → ℝ} {base : E} {height : ℝ}
    (reg : DifferentiableAt ℝ field (base,height)) :
    HasDerivAt (fun time => field (base,time)) (fderiv ℝ field (base,height) (0,1)) height :=
  (reg.hasFDerivAt.comp height (hasFDerivAt_prodMk_right base height)).hasDerivAt

theorem branch_on [CompleteSpace E] {domain : Set E} (opened : IsOpen domain) {height : ℝ} (pos : 0 < height)
    {field : E × ℝ → ℝ}
    (reg : ∀ base ∈ domain, ∀ time ∈ Icc (-height) height, ContDiffAt ℝ ∞ field (base,time))
    (rise : ∀ base ∈ domain, ∀ time ∈ Icc (-height) height, 0 < fderiv ℝ field (base,time) (0,1))
    (bracket : ∀ base ∈ domain, field (base,-height) < 0 ∧ 0 < field (base,height)) :
    ∃ graph : E → ℝ, ∀ base ∈ domain, ContDiffAt ℝ ∞ graph base ∧ graph base ∈ Ioo (-height) height ∧
      ∀ time ∈ Icc (-height) height, field (base,time) = 0 ↔ time = graph base := by
  let strip := Icc (-height) height
  have derivative (base : E) (hb : base ∈ domain) (time : ℝ) (ht : time ∈ strip) :=
    vertical_deriv ((reg base hb time ht).differentiableAt (by simp))
  have cont (base : E) (hb : base ∈ domain) : ContinuousOn (fun time => field (base,time)) strip :=
    fun time ht => (derivative base hb time ht).continuousAt.continuousWithinAt
  have mono (base : E) (hb : base ∈ domain) : StrictMonoOn (fun time => field (base,time)) strip := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cont base hb)
    intro time inside
    rw [(derivative base hb time (interior_subset inside)).deriv]
    exact rise base hb _ (interior_subset inside)
  have existsRoot (base : E) (hb : base ∈ domain) : ∃ time ∈ strip, field (base,time) = 0 :=
    intermediate_value_Icc (by linarith : -height ≤ height) (cont base hb)
      ⟨(bracket base hb).1.le, (bracket base hb).2.le⟩
  classical
  let graph := fun base => if hb : base ∈ domain then (existsRoot base hb).choose else 0
  have solved (base : E) (hb : base ∈ domain) : graph base ∈ strip ∧ field (base,graph base) = 0 := by
    simpa only [graph, dite_eq_left hb] using (existsRoot base hb).choose_spec
  have unique (base : E) (hb : base ∈ domain) (time : ℝ) (ht : time ∈ strip) :
      field (base,time) = 0 ↔ time = graph base := by
    rw [← (solved base hb).2]; exact (mono base hb).injOn.eq_iff ht (solved base hb).1
  refine ⟨graph, ?_⟩
  intro base hb
  obtain ⟨inside, zero⟩ := solved base hb
  have interiorRoot : graph base ∈ Ioo (-height) height := by
    refine ⟨lt_of_le_of_ne inside.1 ?_, lt_of_le_of_ne inside.2 ?_⟩
    · intro eqn; rw [← eqn] at zero; exact (bracket base hb).1.ne zero
    · intro eqn; rw [eqn] at zero; exact (bracket base hb).2.ne' zero
  refine ⟨?_, interiorRoot, unique base hb⟩
  have smooth := reg base hb _ inside
  let partialMap := (fderiv ℝ field (base,graph base)).comp (ContinuousLinearMap.inr ℝ E ℝ)
  have partialJet : HasFDerivAt (fun time => field (base,time)) partialMap (graph base) :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have equiv := (derivative base hb _ inside).hasFDerivAt_equiv (rise base hb _ inside).ne'
  have inv : partialMap.IsInvertible := ⟨_, equiv.unique partialJet⟩
  let localRoot := smooth.implicitFunction (by simp) inv
  have localReg : ContDiffAt ℝ ∞ localRoot base := smooth.contDiffAt_implicitFunction (by simp) inv
  have center : localRoot base = graph base := smooth.implicitFunction_apply_self (by simp) inv
  apply localReg.congr_of_eventuallyEq
  filter_upwards [opened.mem_nhds hb, localReg.continuousAt (isOpen_Ioo.mem_nhds (center.symm ▸ interiorRoot)),
    smooth.eventually_apply_implicitFunction (by simp) inv] with arg harg valid same
  exact ((unique arg harg (localRoot arg) (Ioo_subset_Icc_self valid)).mp (same.trans zero)).symm

end Cartan.ScalarMonotoneDiskBranch
