import Mathlib

noncomputable section

open Set Metric Topology

namespace Cartan.RoundTopology

theorem exists_shrunk_shell_embedding {foot target : Type*} [TopologicalSpace foot]
    [CompactSpace foot] [TopologicalSpace target] [T2Space target]
    (shell : foot × ℝ × ℝ → target)
    (hinj : Function.Injective (fun point : foot => shell (point, 0)))
    (hlocal : IsLocalHomeomorphOn shell (univ ×ˢ ({0} : Set (ℝ × ℝ)))) :
    ∃ shrink : ℝ → ℝ, shrink 0 = 0 ∧ (∀ height, shrink (-height) = -shrink height) ∧
      Function.Injective shrink ∧ IsOpenEmbedding (fun z : foot × ℝ × ℝ =>
        shell (z.1, shrink z.2.1, shrink z.2.2)) := by
  let core := (univ : Set foot) ×ˢ ({0} : Set (ℝ × ℝ))
  have coreInj : InjOn shell core := by
    rintro ⟨p, u⟩ ⟨_, hu⟩ ⟨q, v⟩ ⟨_, hv⟩ hpq
    change u = 0 at hu
    change v = 0 at hv
    subst u
    subst v
    rw [hinj hpq]
  obtain ⟨region, hopen, hcontains, hinjective⟩ := coreInj.exists_isOpen_superset
    (isCompact_univ.prod isCompact_singleton) (fun x hx => hlocal.continuousAt hx) (by
      intro x hx
      obtain ⟨chart, hsource, heq⟩ := hlocal x hx
      exact ⟨chart.source, chart.open_source.mem_nhds hsource, heq ▸ chart.injOn⟩)
  let good : Set (foot × ℝ × ℝ) := {x | ∃ chart : OpenPartialHomeomorph _ target,
    x ∈ chart.source ∧ shell = chart}
  have openGood : IsOpen good := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨chart, hx, heq⟩
    exact Filter.mem_of_superset (chart.open_source.mem_nhds hx) (fun y hy => ⟨chart, hy, heq⟩))
  obtain ⟨feet, params, _, hparams, hfeet, hzero, hprod⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set foot)) (isCompact_singleton (x := (0 : ℝ × ℝ)))
    (hopen.inter openGood) (fun x hx => ⟨hcontains hx, hlocal x hx⟩)
  obtain ⟨width, hwidth, hball⟩ := Metric.isOpen_iff.mp hparams 0 (hzero (mem_singleton _))
  let shrink := fun height : ℝ => width * ((orderIsoIooNegOneOne ℝ height : Ioo (-1 : ℝ) 1) : ℝ)
  have hshrink : IsOpenEmbedding shrink := (Homeomorph.mulLeft₀ width hwidth.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hformula (height : ℝ) : shrink height = width * (height / (1 + |height|)) := by
    unfold shrink orderIsoIooNegOneOne
    rfl
  have hbound (height : ℝ) : dist (shrink height) 0 < width := by
    simp only [shrink, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hwidth]
    simpa using (mul_lt_mul_of_pos_left (abs_lt.mpr (orderIsoIooNegOneOne ℝ height).property) hwidth)
  let rescale := Prod.map (id : foot → foot) (Prod.map shrink shrink)
  have hscale : IsOpenEmbedding rescale := IsOpenEmbedding.id.prodMap (hshrink.prodMap hshrink)
  have hregion (z : foot × ℝ × ℝ) : rescale z ∈ region ∩ good := by
    apply hprod
    refine ⟨hfeet (mem_univ _), hball ?_⟩
    exact max_lt (hbound z.2.1) (hbound z.2.2)
  have localGood : IsLocalHomeomorphOn shell good := fun _ hx => hx
  have composed : IsLocalHomeomorph (shell ∘ rescale) := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (localGood.comp hscale.isLocalHomeomorph.isLocalHomeomorphOn (fun z _ => (hregion z).2))
  refine ⟨shrink, by simp [hformula], fun height => by simp [hformula, neg_div], hshrink.injective, ?_⟩
  exact composed.isOpenEmbedding_of_injective (fun {x y} hxy =>
    hscale.injective (hinjective (hregion x).1 (hregion y).1 hxy))

end Cartan.RoundTopology
