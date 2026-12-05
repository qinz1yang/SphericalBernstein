import Cartan.Lib.RoundSphereSimplyConnected
import Cartan.Defs

noncomputable section

open Set Function Filter Topology

namespace Cartan.TransverseSlabTopology

theorem bijective_cover {source base : Type*} [TopologicalSpace source] [TopologicalSpace base]
    [ConnectedSpace source] [SimplyConnectedSpace base] [LocallyPathConnectedSpace base]
    {project : source → base} (cover : IsCoveringMap project) : Bijective project := by
  let start : source := Classical.arbitrary _
  obtain ⟨lift, ⟨initial, right⟩, _⟩ := cover.existsUnique_continuousMap_lifts (ContinuousMap.id base) (project start) start rfl
  have retract (point : base) : project (lift point) = point := congrFun right point
  have left : (lift ∘ project : source → source) = id := by
    apply cover.eq_of_comp_eq (lift.continuous.comp cover.continuous) continuous_id _ start initial
    exact funext (fun point => retract (project point))
  exact ⟨(show LeftInverse lift project from congrFun left).injective, (show RightInverse lift project from retract).surjective⟩

theorem sphere_slice_bijective {dim : ℕ} (hd : 2 ≤ dim) {project : Sphere dim → Sphere dim}
    (loc : IsLocalHomeomorph project) : Bijective project := by
  let : SimplyConnectedSpace (Sphere dim) := RoundTopology.simplyConnectedSpace_sphere_of_two_le hd
  let : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩
  let : LocallyPathConnectedSpace (Sphere dim) := ChartedSpace.locallyPathConnectedSpace (Vec dim) _
  exact bijective_cover (isLocalHomeomorph_iff_isCoveringMap.mp loc)

theorem slab_injective {source base : Type*} [TopologicalSpace source] [CompactSpace source]
    [TopologicalSpace base] [T2Space base] {low high : ℝ} (project : source × ℝ → base) (height : source × ℝ → ℝ)
    (pc : ContinuousOn project (univ ×ˢ Icc low high)) (hc : ContinuousOn height (univ ×ˢ Icc low high))
    (slices : ∀ time ∈ Icc low high, Bijective (fun point => project (point, time)))
    (neighborhood : ∀ pair : source × ℝ, pair.2 ∈ Ioo low high →
      map (fun arg => (project arg, height arg)) (𝓝 pair) = 𝓝 (project pair, height pair)) :
    InjOn (fun arg => (project arg, height arg)) (univ ×ˢ Icc low high) := by
  classical
  let times := Icc low high
  let incl : source × times → source × ℝ := fun pair => (pair.1, pair.2.val)
  have ci : Continuous incl := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have mem (pair : source × times) : incl pair ∈ univ ×ˢ times := ⟨trivial, pair.2.property⟩
  let index : source × times → base × times := fun pair => (project (incl pair), pair.2)
  have pi : Bijective index := by
    constructor
    · rintro ⟨first, a⟩ ⟨second, b⟩ eqn
      obtain rfl : a = b := congrArg Prod.snd eqn
      exact Prod.ext ((slices a a.property).1 (congrArg Prod.fst eqn)) rfl
    · rintro ⟨foot, time⟩
      obtain ⟨point, hp⟩ := (slices time time.property).2 foot
      exact ⟨(point,time), Prod.ext hp rfl⟩
  let equivalence := Equiv.ofBijective index pi
  have ci' : Continuous equivalence := (pc.comp_continuous ci mem).prodMk continuous_snd
  let homeo := ci'.homeoOfEquivCompactToT2
  have undo (pair : base × times) : index (homeo.symm pair) = pair := homeo.apply_symm_apply pair
  have redo (pair : source × times) : homeo.symm (index pair) = pair := homeo.symm_apply_apply pair
  have time_unique (foot : base) (start stop : ℝ) (hs : start ∈ times) (he : stop ∈ times) (lt : start < stop) :
      height (incl (homeo.symm (foot, ⟨start, hs⟩))) ≠ height (incl (homeo.symm (foot, ⟨stop, he⟩))) := by
    intro same
    let level : ℝ → ℝ := fun time => if h : time ∈ times then height (incl (homeo.symm (foot, ⟨time,h⟩))) else 0
    have eqLevel (pair : source × ℝ) (ht : pair.2 ∈ times) (hp : project pair = foot) : level pair.2 = height pair := by
      let lifted : source × times := (pair.1, ⟨pair.2, ht⟩)
      have eqIndex : index lifted = (foot, ⟨pair.2, ht⟩) := Prod.ext hp rfl
      simp only [level, dif_pos ht, ← eqIndex, redo]; rfl
    have cl : ContinuousOn level times := by
      rw [continuousOn_iff_continuous_restrict]
      have cont : Continuous (fun time : times => height (incl (homeo.symm (foot, time)))) :=
        (hc.comp_continuous ci mem).comp (homeo.symm.continuous.comp (continuous_const.prodMk continuous_id))
      exact cont.congr fun time => by simp [level, restrict, time.property]
    have within : Icc start stop ⊆ times := Icc_subset_Icc hs.1 he.2
    obtain ⟨crit, hcrit, extr⟩ := exists_Ioo_extr_on_Icc lt (cl.mono within) (by simpa [level,hs,he] using same)
    have inside := within (Ioo_subset_Icc_self hcrit)
    let pair := incl (homeo.symm (foot, ⟨crit, inside⟩))
    have pr : project pair = foot := congrArg Prod.fst (undo (foot, ⟨crit, inside⟩))
    have tm : pair.2 = crit := congrArg (fun arg : base × times => (arg.2 : ℝ)) (undo (foot, ⟨crit, inside⟩))
    have atcrit : level crit = height pair := tm ▸ eqLevel pair (tm.symm ▸ inside) pr
    let bundle : source × ℝ → base × ℝ := fun arg => (project arg, height arg)
    have image : bundle '' (univ ×ˢ Ioo start stop) ∈ 𝓝 (foot, height pair) := by
      rw [← pr, ← neighborhood pair (by rw [tm]; exact ⟨hs.1.trans_lt hcrit.1, hcrit.2.trans_le he.2⟩)]
      exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, tm.symm ▸ hcrit⟩)
    have near : ∀ᶠ value in 𝓝 (height pair), ∃ time ∈ Icc start stop, level time = value := by
      have cont : Continuous (fun value : ℝ => (foot,value)) := continuous_const.prodMk continuous_id
      filter_upwards [cont.continuousAt.preimage_mem_nhds image] with value hv
      obtain ⟨arg, ha, equal⟩ := hv
      exact ⟨arg.2, Ioo_subset_Icc_self ha.2, (eqLevel arg (within (Ioo_subset_Icc_self ha.2)) (congrArg Prod.fst equal)).trans (congrArg Prod.snd equal)⟩
    rcases extr with minimum | maximum
    · obtain ⟨value, ⟨time, mt, rfl⟩, hv⟩ := (near.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Iio (height pair) ∈ 𝓝[<] (height pair))).exists
      exact (not_lt_of_ge (minimum mt)) (atcrit.symm ▸ hv)
    · obtain ⟨value, ⟨time, mt, rfl⟩, hv⟩ := (near.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (height pair) ∈ 𝓝[>] (height pair))).exists
      exact (not_lt_of_ge (maximum mt)) (atcrit.symm ▸ hv)
  intro first firstMem second secondMem equal
  have hp := congrArg Prod.fst equal
  have hv := congrArg Prod.snd equal
  change project first = project second at hp
  change height first = height second at hv
  let lift (pair : source × ℝ) (ht : pair.2 ∈ times) : source × times := (pair.1, ⟨pair.2, ht⟩)
  have undoFirst := redo (lift first firstMem.2)
  have undoSecond := redo (lift second secondMem.2)
  change homeo.symm (project first, ⟨first.2, firstMem.2⟩) = _ at undoFirst
  change homeo.symm (project second, ⟨second.2, secondMem.2⟩) = _ at undoSecond
  rw [← hp] at undoSecond
  have eqHeight : height (incl (homeo.symm (project first, ⟨first.2, firstMem.2⟩))) =
      height (incl (homeo.symm (project first, ⟨second.2, secondMem.2⟩))) := by rw [undoFirst, undoSecond]; exact hv
  rcases lt_trichotomy first.2 second.2 with lt | eqt | gt
  · exact (time_unique _ _ _ firstMem.2 secondMem.2 lt eqHeight).elim
  · apply Prod.ext _ eqt
    apply (slices first.2 firstMem.2).1
    change project first = project (second.1, first.2)
    rw [eqt]
    exact hp
  · exact (time_unique _ _ _ secondMem.2 firstMem.2 gt eqHeight.symm).elim

end Cartan.TransverseSlabTopology
