import Cartan.Lib.SheetJetConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.SheetJetConvergence

variable {Index Other Base Middle Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Middle] [NormedSpace ℝ Middle] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {along : Filter Index}

theorem JetsThrough.reindex {order : ℕ} {family : Index → Base → Target} {samples : Index → Base}
    {limit : Base → Target} {point : Base} (jets : JetsThrough along order family samples limit point)
    {other : Filter Other} {select : Other → Index} (converges : Tendsto select other along) :
    JetsThrough other order (family ∘ select) (samples ∘ select) limit point :=
  fun degree bound => (jets degree bound).comp converges

structure ConvergesAt (along : Filter Index) (family : Index → Base → Target)
    (limit : Base → Target) (point : Base) : Prop where
  limitSmooth : ContDiffAt ℝ ∞ limit point
  smooth : ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 point, ContDiffAt ℝ ∞ (family sample.1) sample.2
  jets : ∀ order, JetsThrough (along ×ˢ 𝓝 point) order (fun sample => family sample.1) Prod.snd limit point

theorem ConvergesAt.values {family : Index → Base → Target} {limit : Base → Target} {point : Base}
    (conv : ConvergesAt along family limit point) :
    Tendsto (fun sample : Index × Base => family sample.1 sample.2) (along ×ˢ 𝓝 point) (𝓝 (limit point)) :=
  (conv.jets 0).values

theorem convergesAt_of_uniform {family : Index → Base → Target} {limit : Base → Target} {point : Base}
    {carrier : Set Base} (around : carrier ∈ 𝓝 point) (smoothLimit : ContDiffAt ℝ ∞ limit point)
    (late : ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 point, ContDiffAt ℝ ∞ (family sample.1) sample.2)
    (uniform : ∀ degree, TendstoUniformlyOn (fun index => iteratedFDeriv ℝ degree (family index))
      (iteratedFDeriv ℝ degree limit) along carrier) : ConvergesAt along family limit point := by
  refine ⟨smoothLimit, late, fun _ degree _ => ?_⟩
  rw [Metric.tendsto_nhds]
  intro epsilon pos
  have part := Metric.tendstoUniformlyOn_iff.mp (uniform degree) (epsilon / 2) (half_pos pos)
  have cont := Metric.tendsto_nhds.mp (smoothLimit.continuousAt_iteratedFDeriv (k := degree) (by simp)).tendsto
    (epsilon / 2) (half_pos pos)
  filter_upwards [tendsto_fst.eventually part, tendsto_snd.eventually around,
    tendsto_snd.eventually cont] with sample hfamily member hlimit
  have small := hfamily sample.2 member
  rw [dist_comm] at small
  exact (dist_triangle _ (iteratedFDeriv ℝ degree limit sample.2) _).trans_lt
    ((add_lt_add small hlimit).trans_eq (add_halves _))

theorem convergesAt_fixed {field : Base → Target} {domain : Set Base} {point : Base}
    (openDomain : IsOpen domain) (inside : point ∈ domain) (smooth : ContDiffOn ℝ ∞ field domain) :
    ConvergesAt along (fun _ => field) field point := by
  have regular := smooth.contDiffAt (openDomain.mem_nhds inside)
  have near : ∀ᶠ query in 𝓝 point, query ∈ domain := openDomain.mem_nhds inside
  exact ⟨regular, tendsto_snd.eventually (near.mono
    fun _ member => smooth.contDiffAt (openDomain.mem_nhds member)), fun _ => jetsThrough_fixed regular tendsto_snd⟩

theorem ConvergesAt.comp {inner : Index → Base → Middle} {innerLimit : Base → Middle}
    {outer : Index → Middle → Target} {outerLimit : Middle → Target} {point : Base}
    (outerConv : ConvergesAt along outer outerLimit (innerLimit point))
    (innerConv : ConvergesAt along inner innerLimit point) :
    ConvergesAt along (fun index => outer index ∘ inner index) (outerLimit ∘ innerLimit) point := by
  have coupled := tendsto_fst.prodMk innerConv.values
  have regular := coupled.eventually outerConv.smooth
  refine ⟨outerConv.limitSmooth.comp point innerConv.limitSmooth, ?_, fun order => ?_⟩
  · filter_upwards [innerConv.smooth, regular] with sample hinner houter using houter.comp _ hinner
  · exact ((outerConv.jets order).reindex coupled).comp (innerConv.jets order) innerConv.smooth regular
      innerConv.limitSmooth outerConv.limitSmooth

theorem ConvergesAt.congr_germs {first second : Index → Base → Target} {firstLimit secondLimit : Base → Target}
    {point : Base} (conv : ConvergesAt along first firstLimit point)
    (agree : ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 point, first sample.1 =ᶠ[𝓝 sample.2] second sample.1)
    (limitAgree : firstLimit =ᶠ[𝓝 point] secondLimit) : ConvergesAt along second secondLimit point := by
  refine ⟨conv.limitSmooth.congr_of_eventuallyEq limitAgree.symm, ?_,
    fun order => (conv.jets order).congr_germs agree limitAgree⟩
  exact (conv.smooth.and agree).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm

theorem eventually_on_compact {Space : Type*} [TopologicalSpace Space] {carrier : Set Space}
    (compact : IsCompact carrier) {predicate : Index → Space → Prop}
    (localEvent : ∀ point ∈ carrier, ∀ᶠ sample : Index × Space in along ×ˢ 𝓝 point,
      predicate sample.1 sample.2) : ∀ᶠ index in along, ∀ point ∈ carrier, predicate index point :=
  (show ∀ᶠ sample : Index × Space in along ×ˢ 𝓝ˢ carrier, predicate sample.1 sample.2 from
    compact.mem_prod_nhdsSet_of_forall localEvent).curry.mono fun _ h => h.self_of_nhdsSet

end Cartan.SheetJetConvergence
