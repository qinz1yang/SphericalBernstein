import Cartan.Lib.SheetLocalJetLimits
import Mathlib

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Cartan.SheetJetConvergence

variable {Index Base Left Right : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Left] [NormedSpace ℝ Left] [NormedAddCommGroup Right] [NormedSpace ℝ Right]
  {along : Filter Index} {point : Base}

theorem ConvergesAt.prodMk {first : Index → Base → Left} {second : Index → Base → Right}
    {firstLimit : Base → Left} {secondLimit : Base → Right}
    (left : ConvergesAt along first firstLimit point) (right : ConvergesAt along second secondLimit point) :
    ConvergesAt along (fun index query => (first index query, second index query))
      (fun query => (firstLimit query, secondLimit query)) point := by
  refine ⟨left.limitSmooth.prodMk right.limitSmooth,
    (left.smooth.and right.smooth).mono fun _ h => h.1.prodMk h.2, fun order degree bound => ?_⟩
  rw [iteratedFDeriv_prodMk left.limitSmooth right.limitSmooth (by simp)]
  have coupled := ((left.jets order) degree bound).prodMk_nhds ((right.jets order) degree bound)
  have continuousProduct := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin degree => Base) Left Right).continuous
  apply (continuousProduct.continuousAt.tendsto.comp coupled).congr'
  filter_upwards [left.smooth, right.smooth] with sample hl hr
  exact (iteratedFDeriv_prodMk hl hr (by simp)).symm

theorem convergesAt_global (field : Base → Left) (smooth : ContDiff ℝ ∞ field) :
    ConvergesAt along (fun _ => field) field point :=
  convergesAt_fixed isOpen_univ (mem_univ _) smooth.contDiffOn

theorem ConvergesAt.add {first second : Index → Base → Left} {firstLimit secondLimit : Base → Left}
    (left : ConvergesAt along first firstLimit point) (right : ConvergesAt along second secondLimit point) :
    ConvergesAt along (fun index query => first index query + second index query)
      (fun query => firstLimit query + secondLimit query) point :=
  (convergesAt_global (fun pair : Left × Left => pair.1 + pair.2) (contDiff_fst.add contDiff_snd)).comp
    (left.prodMk right)

theorem ConvergesAt.mul {first second : Index → Base → ℝ} {firstLimit secondLimit : Base → ℝ}
    (left : ConvergesAt along first firstLimit point) (right : ConvergesAt along second secondLimit point) :
    ConvergesAt along (fun index query => first index query * second index query)
      (fun query => firstLimit query * secondLimit query) point :=
  (convergesAt_global (fun pair : ℝ × ℝ => pair.1 * pair.2) (contDiff_fst.mul contDiff_snd)).comp
    (left.prodMk right)

theorem convergesAt_finset_sum {Label : Type*} (labels : Finset Label) (fields : Label → Index → Base → Left)
    (limits : Label → Base → Left) (conv : ∀ label ∈ labels, ConvergesAt along (fields label) (limits label) point) :
    ConvergesAt along (fun index query => ∑ label ∈ labels, fields label index query)
      (fun query => ∑ label ∈ labels, limits label query) point := by
  classical
  induction labels using Finset.induction_on with
  | empty => simpa using (convergesAt_global (along := along) (point := point) (fun _ : Base => (0 : Left)) contDiff_const)
  | insert label labels fresh ih =>
    simpa [Finset.sum_insert fresh] using (conv label (Finset.mem_insert_self ..)).add
      (ih fun other hm => conv other (Finset.mem_insert_of_mem hm))

omit [NormedSpace ℝ Base] in
theorem eventually_germs_of_eventually {predicate : Index → Base → Prop}
    (near : ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 point, predicate sample.1 sample.2) :
    ∀ᶠ sample : Index × Base in along ×ˢ 𝓝 point, ∀ᶠ query in 𝓝 sample.2, predicate sample.1 query := by
  obtain ⟨first, hf, second, hs, includes⟩ := eventually_prod_iff.mp near
  exact eventually_prod_iff.mpr ⟨first, hf, _, eventually_eventually_nhds.mpr hs,
    fun {_} hi {_} hq => hq.mono (fun _ h => includes hi h)⟩

end Cartan.SheetJetConvergence
