import Mathlib

noncomputable section

open Filter Set Topology Function
open scoped ContDiff

namespace Cartan.Round

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem parameter_inverse_chart {family : ℝ × E → E} {point : E}
    (hsmooth : ContDiffAt ℝ ∞ family (0, point))
    (hid : (fun x => family (0, x)) =ᶠ[𝓝 point] id) :
    ∃ chart : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      (∀ arg, chart arg = (arg.1, family arg)) ∧ (0, point) ∈ chart.source ∧
      (0, point) ∈ chart.target ∧ ContDiffAt ℝ ∞ chart.symm (0, point) := by
  let derivMap := fderiv ℝ family (0, point)
  have hd := (hsmooth.differentiableAt (by simp)).hasFDerivAt
  have hspatial : derivMap.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.id ℝ E := by
    exact (hd.comp point (hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 point)).unique
      ((hasFDerivAt_id point).congr_of_eventuallyEq hid)
  let shear := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (derivMap.comp (ContinuousLinearMap.inl ℝ ℝ E))
  let joint := fun arg : ℝ × E => (arg.1, family arg)
  have hjoint : ContDiffAt ℝ ∞ joint (0, point) := contDiffAt_fst.prodMk hsmooth
  have hjd : HasFDerivAt joint (shear : (ℝ × E) →L[ℝ] ℝ × E) (0, point) := by
    have hm : (shear : (ℝ × E) →L[ℝ] ℝ × E) = (ContinuousLinearMap.fst ℝ ℝ E).prod derivMap := by
      apply ContinuousLinearMap.ext; intro arg
      refine Prod.ext ?_ ?_
      · rfl
      change arg.2 + derivMap (arg.1, 0) = derivMap arg
      have hr := DFunLike.congr_fun hspatial arg.2
      change derivMap (0, arg.2) = arg.2 at hr
      calc
        _ = derivMap (0, arg.2) + derivMap (arg.1, 0) := congrArg (· + derivMap (arg.1, 0)) hr.symm
        _ = _ := by rw [← map_add]; simp
    rw [hm]; exact hasFDerivAt_fst.prodMk hd
  have hj0 : joint (0, point) = (0, point) := Prod.ext rfl hid.eq_of_nhds
  refine ⟨hjoint.toOpenPartialHomeomorph joint hjd (by simp), fun _ => rfl,
    hjoint.mem_toOpenPartialHomeomorph_source hjd _, ?_, ?_⟩
  · simpa only [hj0] using hjoint.image_mem_toOpenPartialHomeomorph_target hjd (by simp)
  · change ContDiffAt ℝ ∞ (hjoint.localInverse hjd (by simp)) _
    simpa only [hj0] using hjoint.to_localInverse hjd (by simp)

theorem compact_parameter_inverse {family : ℝ × E → E} {region : Set E}
    (hcompact : IsCompact region)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ ∞ family (0, point))
    (hid : ∀ point ∈ region, (fun x => family (0, x)) =ᶠ[𝓝 point] id) :
    ∃ inverse : ℝ × E → E,
      (∀ᶠ time in 𝓝 (0 : ℝ), ∀ point ∈ region, inverse (time, family (time, point)) = point) ∧
      ∀ point ∈ interior region, inverse (0, point) = point ∧
        ContDiffAt ℝ ∞ inverse (0, point) ∧
        ∀ᶠ arg in 𝓝 ((0 : ℝ), point), family (arg.1, inverse arg) = arg.2 := by
  have charts point (hp : point ∈ region) := parameter_inverse_chart (hsmooth point hp) (hid point hp)
  have injectiveTimes : ∀ᶠ time in 𝓝 (0 : ℝ), InjOn (fun x => family (time, x)) region := by
    have hpair := (hcompact.prod hcompact).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun time pair => family (time, pair.1) = family (time, pair.2) → pair.1 = pair.2)
    suffices h : ∀ᶠ time in 𝓝 (0 : ℝ), ∀ pair ∈ region ×ˢ region,
        family (time, pair.1) = family (time, pair.2) → pair.1 = pair.2 by
      filter_upwards [h] with time ht using fun x hx y hy => ht (x, y) ⟨hx, hy⟩
    apply hpair
    rintro ⟨left, right⟩ ⟨hl, hr⟩
    let fstArg := fun arg : ℝ × (E × E) => (arg.1, arg.2.1)
    let sndArg := fun arg : ℝ × (E × E) => (arg.1, arg.2.2)
    have hlc : Continuous fstArg := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hrc : Continuous sndArg := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    by_cases heq : left = right
    · subst right
      obtain ⟨chart, hc, hsrc, -, -⟩ := charts left hl
      filter_upwards [hlc.continuousAt (chart.open_source.mem_nhds hsrc),
        hrc.continuousAt (chart.open_source.mem_nhds hsrc)] with arg ha hb hab
      exact congrArg Prod.snd (chart.injOn ha hb (by rw [hc, hc]; exact Prod.ext rfl hab))
    · have hne : family (0, left) ≠ family (0, right) := by
        simpa only [(hid left hl).eq_of_nhds, (hid right hr).eq_of_nhds, id_eq] using heq
      have hc1 := (hsmooth left hl).continuousAt.comp (f := fstArg) (x := (0, left, right)) hlc.continuousAt
      have hc2 := (hsmooth right hr).continuousAt.comp (f := sndArg) (x := (0, left, right)) hrc.continuousAt
      filter_upwards [(hc1.ne_iff_eventually_ne hc2).mp hne] with arg ha using fun he => (ha he).elim
  let inverse := fun arg : ℝ × E => invFunOn (fun x => family (arg.1, x)) region arg.2
  refine ⟨inverse, ?_, ?_⟩
  · filter_upwards [injectiveTimes] with time ht point hp
    exact ht (invFunOn_apply_mem hp) hp (invFunOn_apply_eq (f := fun x => family (time, x)) hp)
  intro point hpoint
  have hp := interior_subset hpoint
  obtain ⟨chart, hc, hsrc, htgt, hsm⟩ := charts point hp
  have hsym : chart.symm (0, point) = (0, point) := by
    have hself : chart (0, point) = (0, point) := (hc _).trans (Prod.ext rfl (hid point hp).eq_of_nhds)
    simpa only [hself] using chart.left_inv hsrc
  have hmem : ∀ᶠ arg : ℝ × E in 𝓝 (0, point), (chart.symm arg).2 ∈ region := by
    apply (continuous_snd.continuousAt.comp hsm.continuousAt).preimage_mem_nhds
    change region ∈ 𝓝 (chart.symm (0, point)).2
    rw [hsym]; exact mem_interior_iff_mem_nhds.mp hpoint
  have hlocal : ∀ᶠ arg : ℝ × E in 𝓝 (0, point),
      inverse arg = (chart.symm arg).2 ∧ family (arg.1, inverse arg) = arg.2 := by
    filter_upwards [continuous_fst.continuousAt (x := ((0 : ℝ), point)) injectiveTimes,
      chart.open_target.mem_nhds htgt, hmem] with arg hinj htar hreg
    have hinv := chart.right_inv htar
    rw [hc] at hinv
    have hfst := congrArg Prod.fst hinv
    have hsnd := congrArg Prod.snd hinv
    change (chart.symm arg).1 = arg.1 at hfst
    change family (chart.symm arg) = arg.2 at hsnd
    have heq : family (arg.1, (chart.symm arg).2) = arg.2 := by simpa only [← hfst, Prod.mk.eta] using hsnd
    let slice := fun x => family (arg.1, x)
    have hex : ∃ x ∈ region, slice x = arg.2 := ⟨_, hreg, heq⟩
    exact ⟨hinj (invFunOn_mem (f := slice) hex) hreg ((invFunOn_eq (f := slice) hex).trans heq.symm), invFunOn_eq (f := slice) hex⟩
  have heq : inverse =ᶠ[𝓝 (0, point)] fun arg => (chart.symm arg).2 := hlocal.mono fun _ => And.left
  refine ⟨heq.eq_of_nhds.trans (congrArg Prod.snd hsym), (contDiffAt_snd.comp _ hsm).congr_of_eventuallyEq heq,
    hlocal.mono fun _ => And.right⟩

end Cartan.Round
