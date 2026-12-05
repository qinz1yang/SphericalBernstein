import Cartan.Lib.ShortGraphChartJets

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.CompactGraphTestPairing

open ShortGraphChartJets

variable {dim amb : ℕ} {Carrier : Type*} [TopologicalSpace Carrier] [CompactSpace Carrier]

set_option backward.isDefEq.respectTransparency false in
theorem compact_pairing {measure : Measure (Vec dim)} [IsFiniteMeasureOnCompacts measure]
    {region : Set (Vec dim)} (compact : IsCompact region) {foot : Vec dim → Carrier} (hc : Continuous foot)
    {rate : Vec dim → Jet amb →L[ℝ] ℝ} (hr : ContinuousOn rate region) :
    ∃ form : C(Carrier, Jet amb) →L[ℝ] ℝ, ∀ field : C(Carrier, Jet amb),
      form field = ∫ point in region, rate point (field (foot point)) ∂measure := by
  have integrable (field : C(Carrier, Jet amb)) : IntegrableOn (fun point => rate point (field (foot point))) region measure :=
    (hr.clm_apply (field.continuous.comp hc).continuousOn).integrableOn_compact compact
  let raw : C(Carrier, Jet amb) →ₗ[ℝ] ℝ := {
    toFun := fun field => ∫ point in region, rate point (field (foot point)) ∂measure
    map_add' := by intro a b; simp only [ContinuousMap.add_apply, map_add, integral_add (integrable a) (integrable b)]
    map_smul' := by intro c a; simp only [ContinuousMap.smul_apply, map_smul, integral_smul, RingHom.id_apply] }
  have normC := @continuous_norm (Jet amb →L[ℝ] ℝ) _
  have normCont : ContinuousOn (fun x => ‖rate x‖) region := normC.comp_continuousOn hr
  obtain ⟨cap, bound⟩ := compact.bddAbove_image normCont
  letI : IsFiniteMeasure (measure.restrict region) := ⟨by simpa using compact.measure_lt_top (μ := measure)⟩
  suffices estimate : ∀ field, ‖raw field‖ ≤ (cap * (measure.restrict region).real univ) * ‖field‖ by
    let form := LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C(Carrier, Jet amb)) (F := ℝ)
      raw (cap * (measure.restrict region).real univ) estimate
    exact ⟨{ toLinearMap := raw, cont := form.continuous }, fun field => rfl⟩
  intro field
  calc
    ‖raw field‖ ≤ (cap * ‖field‖) * (measure.restrict region).real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ae_restrict_mem (μ := measure) compact.measurableSet] with point member
      have hb : ‖rate point‖ ≤ cap := bound ⟨point, member, rfl⟩
      exact ((rate point).le_opNorm _).trans (mul_le_mul hb
        (field.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg (rate point)).trans hb))
    _ = _ := by ring

theorem chart_area_eq {position : Vec dim → Vec amb} {ray : Vec dim × ℝ → Vec amb}
    (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) {field : Vec amb → ℝ} (hf : ContDiff ℝ 2 field)
    {piece : Set (Vec dim)} (hm : MeasurableSet piece)
    (rank : ∀ point ∈ piece, Function.Injective (tangent position ray (point, jet field (position point))))
    (inj : InjOn (graph position ray field) piece) :
    (μH[(dim : ℝ)] (graph position ray field '' piece)).toReal =
      ∫ point in piece, density position ray (point, jet field (position point)) ∂μH[(dim : ℝ)] := by
  have law := PatchHausdorffArea.injective_area_formula_of_injective_derivative hm
    (fun point _ => (graph_derivative position ray hp hr hf point).hasFDerivWithinAt) rank inj
  rw [finrank_euclideanSpace_fin] at law
  rw [law]
  apply (integral_eq_lintegral_of_nonneg_ae _ _).symm
  · exact .of_forall fun point => LinearMap.normDet_nonneg _
  · exact (PatchHausdorffArea.continuous_normDet.comp ((tangent_regular position ray hp hr).continuous.comp
      (continuous_id.prodMk ((jet_regular hf).continuous.comp hp.continuous)))).aestronglyMeasurable

theorem chart_area_finite {position : Vec dim → Vec amb} {ray : Vec dim × ℝ → Vec amb}
    (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) {field : Vec amb → ℝ} (hf : ContDiff ℝ 2 field)
    {piece region : Set (Vec dim)} (hm : MeasurableSet piece) (sub : piece ⊆ region) (compact : IsCompact region)
    (rank : ∀ point ∈ piece, Function.Injective (tangent position ray (point, jet field (position point))))
    (inj : InjOn (graph position ray field) piece) : μH[(dim : ℝ)] (graph position ray field '' piece) ≠ ⊤ := by
  have law := PatchHausdorffArea.injective_area_formula_of_injective_derivative hm
    (fun point _ => (graph_derivative position ray hp hr hf point).hasFDerivWithinAt) rank inj
  rw [finrank_euclideanSpace_fin] at law
  rw [law]
  have cont : Continuous (fun x => density position ray (x, jet field (position x))) :=
    PatchHausdorffArea.continuous_normDet.comp ((tangent_regular position ray hp hr).continuous.comp
      (continuous_id.prodMk ((jet_regular hf).continuous.comp hp.continuous)))
  haveI : IsFiniteMeasureOnCompacts (μH[(dim : ℝ)] : Measure (Vec dim)) := by
    rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dim)]; infer_instance
  exact (lintegral_ofReal_ne_top_iff_integrable cont.aestronglyMeasurable
    (.of_forall fun x => LinearMap.normDet_nonneg _)).mpr ((cont.continuousOn.integrableOn_compact compact).mono_set sub)

theorem chart_firstVariation {position : Vec dim → Vec amb} {ray : Vec dim × ℝ → Vec amb}
    (hp : ContDiff ℝ 2 position) (hr : ContDiff ℝ 2 ray) {height : Vec amb → ℝ} (hh : ContDiff ℝ 2 height)
    {piece region : Set (Vec dim)} (hm : MeasurableSet piece) (hsub : piece ⊆ region) (hk : IsCompact region)
    {foot : Vec dim → Carrier} (hc : Continuous foot)
    (hbase : ∀ point ∈ region, Function.Injective (tangent position ray (point, jet height (position point)) )) :
    ∃ form : C(Carrier, Jet amb) →L[ℝ] ℝ, ∀ {test : Vec amb → ℝ}, ContDiff ℝ 2 test →
      ∀ trace : C(Carrier, Jet amb), (∀ x, trace (foot x) = jet test (position x)) →
      (∀ᶠ t : ℝ in 𝓝 0, InjOn (graph position ray (height + t • test)) piece ∧ ∀ x ∈ region,
        Function.Injective (tangent position ray (x, jet (height + t • test) (position x)))) →
      HasDerivAt (fun t : ℝ => (μH[(dim : ℝ)] (graph position ray (height + t • test) '' piece)).toReal)
        (form trace) 0 := by
  let haus : Measure (Vec dim) := μH[(dim : ℝ)]
  let mass := haus.restrict piece
  haveI : IsFiniteMeasureOnCompacts haus := by
    dsimp [haus]; rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := dim)]; infer_instance
  let base := fun x => jet height (position x)
  have cb : Continuous base := (jet_regular hh).continuous.comp hp.continuous
  let rate := fun x => (fderiv ℝ (density position ray) (x, base x)).comp (ContinuousLinearMap.inr ℝ (Vec dim) (Jet amb))
  have partialCont {p : Vec dim × Jet amb} (rank : Function.Injective (tangent position ray p)) :
      ContinuousAt (fderiv ℝ (density position ray)) p :=
    ((density_regular position ray hp hr rank).fderiv_right (m := 0) (by decide)).continuousAt
  have cr : ContinuousOn rate region := fun x hx => (((partialCont (hbase x hx)).comp (f := fun y => (y, base y))
    (continuous_id.prodMk cb).continuousAt).clm_comp continuousAt_const).continuousWithinAt
  obtain ⟨form, formula⟩ := compact_pairing (measure := mass) hk hc cr
  refine ⟨form, ?_⟩
  intro test ht trace htrace near
  obtain ⟨times, ⟨htime, hcompact⟩, good⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp near
  let direction := fun x => jet test (position x)
  let line := fun q : ℝ × Vec dim => (q.2, base q.2 + q.1 • direction q.2)
  have cd : Continuous direction := (jet_regular ht).continuous.comp hp.continuous
  have cl : Continuous line := continuous_snd.prodMk ((cb.comp continuous_snd).add (continuous_fst.smul (cd.comp continuous_snd)))
  have inj {time : ℝ} (htm : time ∈ times) {x} (hx : x ∈ region) : Function.Injective (tangent position ray (line (time,x))) := by
    simpa only [jet_affine hh ht] using (good htm).2 x hx
  let value := fun q => density position ray (line q)
  let change := fun q : ℝ × Vec dim => fderiv ℝ (density position ray) (line q) (0, direction q.2)
  have dvalue := Variation.hasDerivAt_setIntegral_compact (measure := mass) (density := value) (density' := change)
    hcompact hk htime (fun q hq => ((density_regular position ray hp hr (inj hq.1 hq.2)).continuousAt.comp cl.continuousAt).continuousWithinAt)
    (fun q hq => (((partialCont (inj hq.1 hq.2)).comp cl.continuousAt).clm_apply
      (continuous_const.prodMk (cd.comp continuous_snd)).continuousAt).continuousWithinAt) (by
      intro t htm x hx
      have slice : HasDerivAt (fun s : ℝ => line (s,x)) (0, direction x) t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_const t x).prodMk (((hasDerivAt_id t).smul_const (direction x)).const_add (base x))
      exact ((density_regular position ray hp hr (inj htm hx)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t slice)
  rw [formula]
  have restrictEq : mass.restrict region = haus.restrict piece := by
    rw [show mass = haus.restrict piece from rfl, Measure.restrict_restrict hk.measurableSet, inter_eq_right.mpr hsub]
  have atZero (x : Vec dim) : change (0,x) = rate x (trace (foot x)) := by
    simp [change, rate, line, direction, htrace]
  simp only [atZero] at dvalue
  apply dvalue.congr_of_eventuallyEq
  filter_upwards [htime] with t htm
  rw [chart_area_eq (field := height + t • test) hp hr (hh.add (ht.const_smul t)) hm (fun x hx => (good htm).2 x (hsub hx)) (good htm).1]
  simp only [value, line, direction, base, jet_affine hh ht, restrictEq, haus]

end Cartan.CompactGraphTestPairing
