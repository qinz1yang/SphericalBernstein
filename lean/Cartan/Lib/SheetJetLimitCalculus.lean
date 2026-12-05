import Mathlib

open Filter Set Topology
open scoped ContDiff

namespace Cartan.SheetJetLimitCalculus

variable {Base Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Value] [NormedSpace ℝ Value]

theorem identify {domain : Set Base} (opened : IsOpen domain)
    {maps : ℕ → Base → Value} (smooth : ∀ᶠ index in atTop, ContDiffOn ℝ ∞ (maps index) domain)
    (jets : (order : ℕ) → Base → Base [×order]→L[ℝ] Value)
    (converge : ∀ order, TendstoLocallyUniformlyOn (fun index => iteratedFDeriv ℝ order (maps index))
      (jets order) atTop domain) :
    ∃ chart : Base → Value, ContDiffOn ℝ ∞ chart domain ∧
      TendstoLocallyUniformlyOn maps chart atTop domain ∧
      ∀ order, EqOn (iteratedFDeriv ℝ order chart) (jets order) domain := by
  let chart := continuousMultilinearCurryFin0 ℝ Base Value ∘ jets 0
  have compatible (order : ℕ) (base : Base) (inside : base ∈ domain) :
      HasFDerivAt (jets order)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (order + 1) => Base) Value
          (jets (order + 1) base)) base := by
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (order + 1) => Base) Value
    have nextConv := curry.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (converge (order + 1))
    have near := opened.mem_nhds inside
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun index => iteratedFDeriv ℝ order (maps index))
      (f' := fun index => curry ∘ iteratedFDeriv ℝ (order + 1) (maps index))
      (g' := curry ∘ jets (order + 1)) (g := jets order) (l := atTop) (x := base)
    · simpa only [opened.nhdsWithin_eq inside] using tendstoLocallyUniformlyOn_iff_filter.mp nextConv base inside
    · filter_upwards [smooth.prod_mk (show ∀ᶠ point in 𝓝 base, point ∈ domain from near)] with pair good
      have diff := ((good.1.contDiffAt (opened.mem_nhds good.2)).differentiableAt_iteratedFDeriv
        (m := order) (by exact_mod_cast ENat.natCast_lt_top order)).hasFDerivAt
      simpa only [fderiv_iteratedFDeriv] using diff
    · exact eventually_of_mem near fun point member => (converge order).tendsto_at member
  have equalJets (order : ℕ) : EqOn (iteratedFDeriv ℝ order chart) (jets order) domain := by
    induction order with
    | zero =>
      intro base _
      simp [iteratedFDeriv_zero_eq_comp, chart]
    | succ order inductionHyp =>
      intro base inside
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        (inductionHyp.eventuallyEq_of_mem (opened.mem_nhds inside)).fderiv_eq,
        (compatible order base inside).fderiv]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  refine ⟨chart, ?_, ?_, equalJets⟩
  · apply contDiffOn_of_differentiableOn
    intro order _
    have within := (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := chart) order opened).trans (equalJets order)
    have diff : DifferentiableOn ℝ (jets order) domain :=
      fun base inside => (compatible order base inside).differentiableAt.differentiableWithinAt
    exact diff.congr within
  · have zeroConv := (continuousMultilinearCurryFin0 ℝ Base Value).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
        (converge 0)
    apply zeroConv.congr
    intro index base _
    simp [iteratedFDeriv_zero_eq_comp]

end Cartan.SheetJetLimitCalculus
