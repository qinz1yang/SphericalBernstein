import Cartan.Lib.FoldedLogOrbitPatches
import Cartan.Lib.FoldedChamberAreaWindow

noncomputable section

open Set Function Topology Real MeasureTheory
open scoped ContDiff ENNReal

namespace Cartan.FoldedWindowOrbitExcision

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights FoldedLogMeridianModel
open FoldedLogOrbitPatches FoldedChamberAreaWindow

def both (box : Window) := box.region ∪ flip ⁻¹' box.region

def outside (box : Window) := signedStrip \ both box

def rest (dim : ℕ) (box : Window) (field : Field (Vec 4)) := closure (orbits dim field (outside box))

theorem flip_flip (site : ℝ × ℝ) : flip (flip site) = site := by simp [FoldedLogOrbitPatches.flip]

theorem flip_signed {site : ℝ × ℝ} (hs : site ∈ signedStrip) : flip site ∈ signedStrip :=
  ⟨trivial,neg_le_neg hs.2.2,by change -site.2 ≤ π/6; linarith [show -(π/6) ≤ site.2 from hs.2.1]⟩

theorem closed_signed (box : Window) : box.closed ⊆ signedStrip := fun _ hs =>
  ⟨trivial,by linarith [(box.closed_inside hs).2.1,pi_pos],(box.closed_inside hs).2.2.le⟩

theorem region_closed (box : Window) : box.region ⊆ box.closed := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem outside_closed (box : Window) : IsClosed (outside box) :=
  (isClosed_univ.prod isClosed_Icc).inter ((isOpen_Ioo.prod isOpen_Ioo).union
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.neg))).isClosed_compl

structure Sweep (dim : ℕ) (field : Field (Vec 4)) (key : ℝ → ℝ) : Prop where
  continuous : ContinuousOn (uncurry field) signedStrip
  unit : ∀ site ∈ signedStrip, ‖uncurry field site‖ = 1
  unique : ∀ {first second : ℝ × ℝ}, first ∈ signedStrip → second ∈ signedStrip → ∀ {point : Sphere (dim+5)},
    point ∈ meridianOrbit dim (uncurry field first) → point ∈ meridianOrbit dim (uncurry field second) → first = second
  read : ∀ {site : ℝ × ℝ} {point : Sphere (dim+5)}, point ∈ meridianOrbit dim (uncurry field site) → readAxis point = key site.1
  mono : StrictMono key
  mirror : ∀ {site : ℝ × ℝ}, site ∈ signedStrip → uncurry field (flip site) = FoldedLabelReflection.mirror (uncurry field site)

variable {dim : ℕ} {field : Field (Vec 4)} {key : ℝ → ℝ}

theorem Sweep.compact (sweep : Sweep dim field key) {sites : Set (ℝ × ℝ)} (hc : IsCompact sites) (sub : sites ⊆ signedStrip) :
    IsCompact (orbits dim field sites) := compact_orbits dim hc (sweep.continuous.mono sub) (fun site h => sweep.unit site (sub h))

theorem Sweep.separate (sweep : Sweep dim field key) {left right : Set (ℝ × ℝ)} (hl : left ⊆ signedStrip) (hr : right ⊆ signedStrip)
    (dis : Disjoint left right) : Disjoint (orbits dim field left) (orbits dim field right) := by
  apply disjoint_left.mpr
  rintro point ⟨site,hs,mem⟩ ⟨other,ho,mem'⟩
  exact disjoint_left.mp dis hs (sweep.unique (hl hs) (hr ho) mem mem' ▸ ho)

theorem Sweep.front_measurable (sweep : Sweep dim field key) (box : Window) : MeasurableSet (orbits dim field box.region) := by
  have compact : IsCompact box.closed := isCompact_Icc.prod isCompact_Icc
  have formula : orbits dim field box.region = orbits dim field box.closed \ orbits dim field (box.closed \ box.region) := by
    ext point; constructor
    · intro mem
      refine ⟨orbits_mono (region_closed box) mem,?_⟩
      exact disjoint_left.mp (sweep.separate ((region_closed box).trans (closed_signed box))
        (sdiff_subset.trans (closed_signed box)) disjoint_sdiff_right) mem
    · rintro ⟨⟨site,hs,mem⟩,off⟩
      exact ⟨site,by_contra fun out => off ⟨site,⟨hs,out⟩,mem⟩,mem⟩
  rw [formula]
  exact (sweep.compact compact (closed_signed box)).measurableSet.diff
    (sweep.compact (compact.diff (isOpen_Ioo.prod isOpen_Ioo)) (sdiff_subset.trans (closed_signed box))).measurableSet

private theorem sigma_iso (dim : ℕ) : Isometry (@sigma dim) := fun left right => (reflection dim).isometry.edist_eq left.val right.val

theorem Sweep.flip_image (sweep : Sweep dim field key) (box : Window) :
    sigma '' orbits dim field box.region = orbits dim field (flip ⁻¹' box.region) := by
  have maps {site : ℝ × ℝ} (valid : site ∈ signedStrip) {point : Sphere (dim+5)} (mem : point ∈ meridianOrbit dim (uncurry field site)) :
      sigma point ∈ meridianOrbit dim (uncurry field (flip site)) := (sweep.mirror valid).symm ▸ sigma_mem point mem
  ext point; constructor
  · rintro ⟨pt,⟨site,hs,mem⟩,rfl⟩
    exact ⟨flip site,by change flip (flip site) ∈ box.region; rwa [flip_flip], maps (closed_signed box (region_closed box hs)) mem⟩
  · rintro ⟨site,hs,mem⟩
    have signed := flip_signed (closed_signed box (region_closed box (show flip site ∈ box.region from hs)))
    rw [flip_flip] at signed
    exact ⟨sigma point,⟨flip site,hs,maps signed mem⟩,Polar.sigma_involutive dim point⟩

private theorem both_signed (box : Window) : both box ⊆ signedStrip := by
  rintro site (h | h)
  · exact closed_signed box (region_closed box h)
  · have mem := flip_signed (closed_signed box (region_closed box (show flip site ∈ box.region from h)))
    rwa [flip_flip] at mem

theorem Sweep.disjoint_rest (sweep : Sweep dim field key) (box : Window) :
    Disjoint (orbits dim field (both box)) (rest dim box field) := by
  apply disjoint_left.mpr
  rintro point ⟨site,hs,mem⟩ limit
  let lo := site.1 - 1
  let hi := site.1 + 1
  let hood := readAxis (dim := dim) ⁻¹' Ioo (key lo) (key hi)
  let clipped := (Icc lo hi ×ˢ labels) ∩ outside box
  have closed : IsClosed (orbits dim field clipped) := (sweep.compact
    ((isCompact_Icc.prod isCompact_Icc).inter_right (outside_closed box)) (fun _ h => h.2.1)).isClosed
  have cut : hood ∩ orbits dim field (outside box) ⊆ orbits dim field clipped := by
    rintro pt ⟨inH,other,ho,mo⟩
    change readAxis pt ∈ Ioo (key lo) (key hi) at inH
    rw [sweep.read mo] at inH
    exact ⟨other,⟨⟨⟨(sweep.mono.lt_iff_lt.mp inH.1).le,(sweep.mono.lt_iff_lt.mp inH.2).le⟩,ho.1.2⟩,ho⟩,mo⟩
  have near : point ∈ hood := by
    change readAxis point ∈ Ioo _ _; rw [sweep.read mem]
    exact ⟨sweep.mono (by dsimp [lo]; linarith),sweep.mono (by dsimp [hi]; linarith)⟩
  have cl := (isOpen_Ioo.preimage (read_continuous dim)).inter_closure (t := orbits dim field (outside box)) ⟨near,limit⟩
  obtain ⟨other,clippedMem,otherMem⟩ := closure_minimal cut closed cl
  have same := sweep.unique (both_signed box hs) clippedMem.2.1 mem otherMem
  exact clippedMem.2.2 (same ▸ hs)

theorem Sweep.mass (sweep : Sweep dim field key) (box : Window) :
    area (closure (orbits dim field signedStrip)) = area (rest dim box field) +
      (area (orbits dim field box.region) + area (orbits dim field box.region)) := by
  let front := orbits dim field box.region
  let back := orbits dim field (flip ⁻¹' box.region)
  let fixed := rest dim box field
  have unionBox : orbits dim field (both box) = front ∪ back := by
    ext point; constructor
    · rintro ⟨site,hs,mem⟩; rcases hs with hl | hr
      · exact Or.inl ⟨_,hl,mem⟩
      · exact Or.inr ⟨_,hr,mem⟩
    · rintro (⟨site,hs,mem⟩ | ⟨site,hs,mem⟩)
      · exact ⟨site,Or.inl hs,mem⟩
      · exact ⟨site,Or.inr hs,mem⟩
  have total : closure (orbits dim field signedStrip) = fixed ∪ (front ∪ back) := by
    rw [← unionBox]
    let slab := Icc box.left box.right ×ˢ labels
    have subSlab : slab ⊆ signedStrip := fun _ h => ⟨trivial,h.2⟩
    have closed := (sweep.compact (sites := slab) (isCompact_Icc.prod isCompact_Icc) subSlab).isClosed
    have close : closure (orbits dim field signedStrip) ⊆ fixed ∪ orbits dim field slab := by
      apply closure_minimal _ (isClosed_closure.union closed)
      rintro pt ⟨site,h,mem⟩
      by_cases move : site ∈ both box
      · have time : site.1 ∈ Ioo box.left box.right := move.elim (fun h => h.1) (fun h => h.1)
        exact Or.inr ⟨site,⟨Ioo_subset_Icc_self time,h.2⟩,mem⟩
      · exact Or.inl (subset_closure ⟨site,⟨h,move⟩,mem⟩)
    refine Subset.antisymm (close.trans (union_subset subset_union_left ?_))
      (union_subset (closure_mono (orbits_mono sdiff_subset)) ((orbits_mono (both_signed box)).trans subset_closure))
    rintro pt ⟨site,h,mem⟩
    by_cases move : site ∈ both box
    · exact Or.inr ⟨site,move,mem⟩
    · exact Or.inl (subset_closure ⟨site,⟨subSlab h,move⟩,mem⟩)
  have disFB : Disjoint front back := by
    apply sweep.separate (fun _ h => both_signed box (Or.inl h)) (fun _ h => both_signed box (Or.inr h))
    apply disjoint_left.mpr; intro site first second
    have pos := box.above.trans first.2.1
    have neg := box.above.trans (show box.bottom < -site.2 from second.2.1)
    linarith
  have disFix : Disjoint fixed (front ∪ back) := unionBox ▸ (sweep.disjoint_rest box).symm
  have refl : sigma '' front = back := sweep.flip_image box
  have measF : MeasurableSet front := sweep.front_measurable box
  have measB : MeasurableSet back := refl ▸ ((sigma_iso dim).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr measF)
  have same : area back = area front := by
    rw [← refl]; exact (sigma_iso dim).hausdorffMeasure_image (Or.inl (by positivity)) _
  rw [total]; unfold area at *
  rw [measure_union disFix (measF.union measB),measure_union disFB measB,same]

end Cartan.FoldedWindowOrbitExcision
