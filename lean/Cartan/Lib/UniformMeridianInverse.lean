import Mathlib

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.UniformMeridianInverse

theorem compact_strip {region : Set ℝ} (compact : IsCompact region) {test : ℝ × ℝ → Prop}
    (near : ∀ label ∈ region, ∀ᶠ pair in 𝓝 ((0 : ℝ), label), test pair) :
    ∃ width > (0 : ℝ), ∀ radial, |radial| < width → ∀ label ∈ region, test (radial, label) := by
  have uniform := compact.eventually_forall_of_forall_eventually (P := fun r z => test (r,z)) near
  obtain ⟨width, positive, bound⟩ := Metric.mem_nhds_iff.mp uniform
  exact ⟨width, positive, fun radial hr => bound (by simpa [Real.dist_eq] using hr)⟩

private theorem local_branch {field : ℝ × ℝ → ℝ} {radius label value : ℝ}
    (regular : ContDiffAt ℝ ∞ field (value, label))
    (slope : 0 < deriv (fun arg => field (arg, label)) value) (level : field (value, label) = radius) :
    ∃ branch : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ branch (radius, label) ∧ branch (radius, label) = value ∧
      ∀ᶠ pair in 𝓝 (radius, label), field (branch pair, pair.2) = pair.1 := by
  let system := fun arg : (ℝ × ℝ) × ℝ => field (arg.2, arg.1.2) - arg.1.1
  have input : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => (arg.2,arg.1.2)) ((radius,label),value) := by fun_prop
  have smooth : ContDiffAt ℝ ∞ system ((radius,label),value) :=
    (regular.comp ((radius,label),value) input).sub (by fun_prop : ContDiffAt ℝ ∞
      (fun arg : (ℝ × ℝ) × ℝ => arg.1.1) ((radius,label),value))
  have line := ((differentiableAt_of_deriv_ne_zero slope.ne').hasDerivAt).sub_const radius
  have along := (smooth.differentiableAt (by simp)).hasFDerivAt.comp value
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (radius,label) value)
  have inv : (fderiv ℝ system ((radius,label),value) ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [← along.fderiv]
    change (fderiv ℝ (fun arg => field (arg,label) - radius) value).IsInvertible
    rw [(line.hasFDerivAt_equiv slope.ne').fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  refine ⟨smooth.implicitFunction (by simp) inv, smooth.contDiffAt_implicitFunction (by simp) inv,
    smooth.implicitFunction_apply_self (by simp) inv, ?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction (by simp) inv] with pair eqn
  exact sub_eq_zero.mp (eqn.trans (sub_eq_zero.mpr level))

theorem exists_inverse {field : ℝ × ℝ → ℝ} (lower upper : ℝ)
    (zero : ∀ z, field (0, z) = 0)
    (regular : ∀ z, ∀ᶠ pair in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ ∞ field pair ∧
      0 < deriv (fun arg => field (arg,pair.2)) pair.1) :
    ∃ inverse : ℝ × ℝ → ℝ, ∀ z ∈ Icc lower upper, inverse (0,z) = 0 ∧
      ∀ᶠ pair in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ inverse pair ∧ field (inverse pair,pair.2) = pair.1 ∧
        (0 < pair.1 → 0 < inverse pair) := by
  obtain ⟨width, hw, strip⟩ := compact_strip (region := Icc (lower-1) (upper+1)) isCompact_Icc
    (test := fun pair => ContDiffAt ℝ ∞ field pair ∧ 0 < deriv (fun arg => field (arg,pair.2)) pair.1)
    (fun z _ => regular z)
  let source := Ioo (-width) width
  let labels := Ioo (lower-1) (upper+1)
  have inSource : (0 : ℝ) ∈ source := ⟨by linarith, hw⟩
  have sourceReg {t z : ℝ} (ht : t ∈ source) (hz : z ∈ labels) :=
    strip t (abs_lt.mpr ht) z (Ioo_subset_Icc_self hz)
  have mono {z : ℝ} (hz : z ∈ labels) : StrictMonoOn (fun t => field (t,z)) source := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    · intro t ht
      exact ((differentiableAt_of_deriv_ne_zero (sourceReg ht hz).2.ne').continuousAt).continuousWithinAt
    · intro t ht
      exact (sourceReg (interior_subset ht) hz).2
  let inverse := fun pair : ℝ × ℝ => Function.invFunOn (fun arg => field (arg,pair.2)) source pair.1
  have select {r z t : ℝ} (hz : z ∈ labels) (ht : t ∈ source) (he : field (t,z) = r) : inverse (r,z) = t := by
    subst r
    exact (mono hz).injOn.leftInvOn_invFunOn ht
  have localData {r z t : ℝ} (hz : z ∈ labels) (ht : t ∈ source) (he : field (t,z) = r) :
      ContDiffAt ℝ ∞ inverse (r,z) ∧ ∀ᶠ pair in 𝓝 (r,z),
        pair.2 ∈ labels ∧ inverse pair ∈ source ∧ field (inverse pair,pair.2) = pair.1 := by
    obtain ⟨branch, smooth, here, graph⟩ := local_branch (sourceReg ht hz).1 (sourceReg ht hz).2 he
    have inside := smooth.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (here ▸ ht : branch (r,z) ∈ source))
    have hl := (continuousAt_snd (p := (r,z))).eventually_mem (isOpen_Ioo.mem_nhds hz)
    have eqn : inverse =ᶠ[𝓝 (r,z)] branch := by
      filter_upwards [inside, hl, graph] with pair hmem hlabel hgraph using select hlabel hmem hgraph
    refine ⟨smooth.congr_of_eventuallyEq eqn, ?_⟩
    filter_upwards [inside, hl, graph, eqn] with pair hmem hlabel hgraph hagree
    exact ⟨hlabel, hagree ▸ hmem, hagree ▸ hgraph⟩
  refine ⟨inverse, fun z hz => ?_⟩
  have hlabel : z ∈ labels := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨select hlabel inSource (zero z), ?_⟩
  filter_upwards [(localData hlabel inSource (zero z)).2] with pair hm
  refine ⟨(localData hm.1 hm.2.1 hm.2.2).1, hm.2.2, fun hp => (mono hm.1).lt_iff_lt inSource hm.2.1 |>.mp ?_⟩
  simpa only [zero, hm.2.2] using hp

end Cartan.UniformMeridianInverse
