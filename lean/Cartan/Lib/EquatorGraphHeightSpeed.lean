import Cartan.Lib.EquatorLatitudeSymmetry

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Cartan.Polar.Latitude

open Cartan.Round

theorem heightSpeed_smoothAlong {dim : ℕ} {height : ℝ × Vec (dim + 6) → ℝ}
    (hsmooth : ∀ point ∈ inSpace (equator dim), ContDiffAt ℝ ∞ height (0, point)) :
    SmoothAlong (dim + 4) (inSpace (equator dim)) (equatorHeightSpeed height) := by
  intro point patch ha
  obtain ⟨hpoint, domain, hb, hopen, hc, _, _, hood, _, hneigh⟩ := ha
  have hp : point ∈ inSpace (equator dim) := by
    have hm : point ∈ patch.chart '' domain := ⟨patch.base, hb, hpoint⟩
    rw [hneigh] at hm; exact hm.1
  have hswap : ContDiffAt ℝ ∞ (Function.uncurry (fun x t => height (t, x))) (point, (0 : ℝ)) :=
    (hsmooth point hp).comp (f := Prod.swap) (point, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := hswap.fderiv (m := (∞ : ℕ∞ω)) (g := fun _ => (0 : ℝ)) contDiffAt_const (by simp)
  have hspeed : ContDiffAt ℝ ∞ (equatorHeightSpeed height) point := hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  rw [← hpoint] at hspeed
  exact hspeed.comp (f := patch.chart) patch.base (hc.contDiffAt (hopen.mem_nhds hb))

theorem signed_graph_speed {dim : ℕ} {family : ℝ × Vec (dim + 6) → Vec (dim + 6)}
    (hdef : SignedDeformation (equator dim) family) {height : ℝ × Vec (dim + 6) → ℝ}
    (hzero : ∀ point ∈ inSpace (equator dim), height (0, point) = 0)
    (hsmooth : ∀ point ∈ inSpace (equator dim), ContDiffAt ℝ ∞ height (0, point))
    (hgraph : variedSurface (equator dim) family =ᶠ[𝓝 (0 : ℝ)] fun time =>
        graph (equator dim) (equatorUnitNormal dim) (fun point => height (time, point))) :
    SignedEquatorTest dim (equatorHeightSpeed height) := by
  obtain ⟨support, hcompact, hband, radius, hr, htime⟩ := hdef.2.2
  have hbound : ∀ᶠ time in 𝓝 (0 : ℝ), ∀ point ∈ inSpace (equator dim), |height (time, point)| < Real.pi / 2 := by
    apply (compact_base dim).eventually_forall_of_forall_eventually
    intro point hp
    exact (hsmooth _ hp).continuousAt.abs.eventually_lt continuousAt_const (by rw [hzero _ hp, abs_zero]; positivity)
  have hradius : ∀ᶠ time : ℝ in 𝓝 0, |time| < radius := continuous_abs.continuousAt.eventually_lt
    continuousAt_const (by simpa using hr)
  refine ⟨heightSpeed_smoothAlong hsmooth, ⟨support, hcompact, hband, ?_⟩, ?_, ?_⟩
  · intro point hp
    have hc : (fun t => height (t, point)) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [hbound, hradius, hgraph] with t hsmall ht hg
      have hfix := (htime t ht).2.1 point hp
      have hn := (mem_base.mp hp.1).1
      have hm : point ∈ inSpace (variedSurface (equator dim) family t) :=
        ⟨⟨point, mem_sphere_zero_iff_norm.mpr hn⟩, ⟨point, hp.1, hfix⟩, rfl⟩
      rw [hg] at hm
      apply height_at_normal_mem hsmall hp.1 (by rw [abs_zero]; positivity)
      simpa [normalPoint] using hm
    exact hc.deriv_eq.trans (deriv_const _ _)
  · intro rot orth point hp
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hbound, hradius, hgraph] with t hsmall ht hg
    have hinv := (htime t ht).2.2.1 rot orth
    rw [hg] at hinv
    have hnormal := normal_mem_graph (fun x => height (t, x)) hp
    have hact := Set.mem_image_of_mem (act rot orth) hnormal
    rw [hinv, act_normal_position] at hact
    exact height_at_normal_mem hsmall (act_mem_base rot orth hp) (hsmall point hp) hact
  · intro point hp
    have he : (fun t => height (t, reflection dim point)) =ᶠ[𝓝 (0 : ℝ)] fun t => -height (t, point) := by
      filter_upwards [hbound, hradius, hgraph] with t hsmall ht hg
      have href := (htime t ht).2.2.2
      rw [hg] at href
      obtain ⟨p, hmem, hval⟩ := normal_mem_graph (fun x => height (t, x)) hp
      have hm := Set.mem_image_of_mem (@sigma dim) hmem
      rw [href] at hm
      have hm' := Set.mem_image_of_mem Subtype.val hm
      change reflection dim p.val ∈ inSpace _ at hm'
      rw [hval, reflect_normal_position] at hm'
      exact height_at_normal_mem hsmall (reflection_mem_base hp) (by rw [abs_neg]; exact hsmall point hp) hm'
    exact he.deriv_eq.trans (deriv.fun_neg)

end Cartan.Polar.Latitude
