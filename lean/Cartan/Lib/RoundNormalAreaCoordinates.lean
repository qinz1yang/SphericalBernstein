import Cartan.Lib.NormalTubeGlobal

noncomputable section

open Set Filter Topology Cartan.Round Cartan.NormalTube
open scoped ContDiff

namespace Cartan.RoundAreaTransport

variable {dim : ℕ} {carrier : Set (Space (dim + 2))}
  {normal : Space (dim + 2) → Space (dim + 2)}
  {chart : Space dim → Space (dim + 2)} {domain : Set (Space dim)}

theorem chartCoordinates (hc : IsNormalChart carrier normal chart domain)
    {base : Space dim} (hb : base ∈ domain) :
    ∃ coord : Space (dim + 2) → Space dim, ContDiffAt ℝ ∞ coord (chart base) ∧
      coord (chart base) = base ∧
      ∀ᶠ point in 𝓝[carrier] (chart base), chart (coord point) = point := by
  obtain ⟨radius, hr, _, _, inverse, _, hopen, hleft, hsmooth⟩ := hc.local_tube hb
  let box := chartBox base radius
  have hbBox : (base, (0 : ℝ), (1 : ℝ)) ∈ box := by
    simp [box, chartBox, hr]
  have zeroSection (val : Space dim) : tubeMap normal chart (val, 0, 1) = chart val := by
    simp [tubeMap, normalPoint]
  have inImage : chart base ∈ tubeMap normal chart '' box :=
    ⟨_, hbBox, zeroSection base⟩
  have isOpenBox : IsOpen box := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hs := hsmooth.contDiffAt ((hopen box Subset.rfl isOpenBox).mem_nhds inImage)
  have hinv {val : Space dim} (hv : val ∈ Metric.ball base radius) :
      (inverse (chart val)).1 = val := by
    have hz : (val, (0 : ℝ), (1 : ℝ)) ∈ box := ⟨hv, by simp [hr], by simp [hr]⟩
    simpa only [zeroSection] using congrArg Prod.fst (hleft _ hz)
  obtain ⟨eta, heta, hcover⟩ := hc.exists_eta hb hr
  refine ⟨fun point => (inverse point).1, contDiffAt_fst.comp _ hs,
    hinv (Metric.mem_ball_self hr), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (chart base) heta)] with point hp hd
  obtain ⟨val, hv, rfl⟩ := hcover point hp hd
  rw [hinv hv]

theorem continuousOn_of_chartwise {E : Type*} [TopologicalSpace E]
    {field : Space (dim + 2) → E} (hreg : Regular dim carrier)
    (hsphere : ∀ point ∈ carrier, ‖point‖ = 1) (hunit : UnitNormal dim carrier normal)
    (hfield : ∀ (patch : Patch dim (dim + 2)), patch.At carrier (patch.chart patch.base) →
      ContinuousAt (field ∘ patch.chart) patch.base) : ContinuousOn field carrier := by
  intro point hp
  obtain ⟨patch, hpoint, dom, hb, hparam⟩ := hreg point hp
  subst point
  have hc : IsNormalChart carrier normal patch.chart dom := ⟨hparam, hsphere, hunit⟩
  obtain ⟨coord, hs, hbase, hright⟩ := chartCoordinates hc hb
  have hcont := hfield patch ⟨rfl, dom, hb, hparam⟩
  rw [← hbase] at hcont
  apply (hcont.comp hs.continuousAt).continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [hright] with pt heq
    exact congrArg field heq.symm
  · exact congrArg field (congrArg patch.chart hbase).symm

theorem chartTransition (hc : IsNormalChart carrier normal chart domain)
    {base : Space dim} (hb : base ∈ domain) {other : Space dim → Space (dim + 2)}
    {dom : Set (Space dim)} (ho : IsNormalChart carrier normal other dom)
    {src : Space dim} (hsrc : src ∈ dom) (heq : other src = chart base) :
    ∃ transition : Space dim → Space dim, ContDiffAt ℝ ∞ transition src ∧
      transition src = base ∧ (chart ∘ transition) =ᶠ[𝓝 src] other := by
  obtain ⟨coord, hc', hbase, hright⟩ := chartCoordinates hc hb
  rw [← heq] at hc' hbase hright
  have hmap : Tendsto other (𝓝 src) (𝓝[carrier] (other src)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(ho.contDiffAt_X hsrc).continuousAt,
      (ho.eventually_mem hsrc).mono fun _ hval => ho.mem hval⟩
  exact ⟨coord ∘ other, hc'.comp src (ho.contDiffAt_X hsrc), hbase, hmap.eventually hright⟩

end Cartan.RoundAreaTransport
