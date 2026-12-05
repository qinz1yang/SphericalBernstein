import Cartan.Spec.folded_test_meridian_cutoff_translation
import Cartan.Lib.CylinderChamberDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open FoldedTestMeridian

private theorem meridian_cutoff_speed (test : Folded.chamberTests) :
    ∃ speed : Site → ℝ, ContDiff ℝ Round.smoothOrder speed ∧
      ∃ core : Set Site, IsCompact core ∧ core ⊆ openTube ∧
        (∀ site ∉ core, speed site = 0) ∧
        ∀ site : Site, |site.2| ≤ 1 / 2 ^ 23 →
          speed site = test.val site.1 - test.val (site.1.1, -site.1.2) := by
  obtain ⟨testSmooth, testCompact, testStrip⟩ := CylinderChamberDensity.test_properties test
  let mirror : ℝ × ℝ → ℝ × ℝ := fun base => (base.1, -base.2)
  have mirrorSmooth : ContDiff ℝ Round.smoothOrder mirror :=
    contDiff_fst.prodMk contDiff_snd.neg
  let bases := tsupport test.val ∪ mirror '' tsupport test.val
  have compactSupport : IsCompact (tsupport test.val) := testCompact
  have basesCompact : IsCompact bases :=
    compactSupport.union (compactSupport.image mirrorSmooth.continuous)
  have basesInterior : ∀ base ∈ bases, base.2 ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) := by
    intro base member
    have widthPos : 0 < Real.pi / 6 := by positivity
    rcases member with original | ⟨source, inside, rfl⟩
    · have bounds := (testStrip original).2
      exact ⟨(neg_lt_zero.mpr widthPos).trans bounds.1, bounds.2⟩
    · have bounds := (testStrip inside).2
      exact ⟨neg_lt_neg bounds.2, (neg_lt_zero.mpr bounds.1).trans widthPos⟩
  let cutoff : ContDiffBump (0 : ℝ) := ⟨1 / 2 ^ 23, 1 / 2 ^ 20, by norm_num, by norm_num⟩
  let speed : Site → ℝ := fun site => cutoff site.2 * (test.val site.1 - test.val (mirror site.1))
  have speedSmooth : ContDiff ℝ Round.smoothOrder speed :=
    (cutoff.contDiff.comp contDiff_snd).mul
      ((testSmooth.comp contDiff_fst).sub ((testSmooth.comp mirrorSmooth).comp contDiff_fst))
  let core := bases ×ˢ Metric.closedBall (0 : ℝ) cutoff.rOut
  refine ⟨speed, speedSmooth, core, basesCompact.prod (isCompact_closedBall ..), ?_, ?_, ?_⟩
  · intro site member
    refine ⟨⟨mem_univ _, basesInterior _ member.1⟩, ?_⟩
    have bound : |site.2| ≤ (1 / 2 ^ 20 : ℝ) := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, cutoff] using member.2
    exact abs_lt.mp (bound.trans_lt (by norm_num : (1 / 2 ^ 20 : ℝ) < 1 / 2 ^ 18))
  · intro site outside
    by_cases inBases : site.1 ∈ bases
    · have far : ¬ dist site.2 0 ≤ cutoff.rOut := fun near => outside ⟨inBases, near⟩
      simp [speed, cutoff.zero_of_le_dist (lt_of_not_ge far).le]
    · have original : site.1 ∉ tsupport test.val := fun member => inBases (Or.inl member)
      have reflected : mirror site.1 ∉ tsupport test.val := fun member =>
        inBases (Or.inr ⟨mirror site.1, member, by simp [mirror]⟩)
      simp [speed, image_eq_zero_of_notMem_tsupport original,
        image_eq_zero_of_notMem_tsupport reflected]
  · intro site inner
    have near : site.2 ∈ Metric.closedBall (0 : ℝ) cutoff.rIn := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, cutoff] using inner
    simp [speed, cutoff.one_of_mem_closedBall near, mirror]

theorem folded_test_meridian_cutoff_translation : Spec.folded_test_meridian_cutoff_translation := by
  classical
  intro ray injective inBand raySmooth imageOpen read leftInv readSmooth test
  obtain ⟨speed, speedSmooth, core, coreCompact, coreInside, speedOff, speedInner⟩ :=
    meridian_cutoff_speed test
  let chart := ray '' openTube
  let carrier := ray '' core
  have carrierCompact : IsCompact carrier := coreCompact.image_of_continuousOn
    (fun site member => (raySmooth site (coreInside member).1.2).continuousAt.continuousWithinAt)
  have carrierChart : carrier ⊆ chart := image_mono coreInside
  let shift : ℝ × Site → Site := fun arg => (arg.2.1, arg.2.2 + arg.1 * speed arg.2)
  have shiftSmooth : ContDiff ℝ Round.smoothOrder shift :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_fst.mul (speedSmooth.comp contDiff_snd)))
  let inChart : ℝ × Vec 3 → Vec 3 := fun arg => ray (shift (arg.1, read arg.2))
  let motion : ℝ × Vec 3 → Vec 3 := fun arg => if arg.2 ∈ chart then inChart arg else arg.2
  have onRay (amp : ℝ) (site : Site) (inside : site ∈ openTube) :
      motion (amp, ray site) = ray (shift (amp, site)) := by
    have member : ray site ∈ chart := ⟨site, inside, rfl⟩
    change (if ray site ∈ chart then ray (shift (amp, read (ray site))) else ray site) = _
    rw [if_pos member, leftInv inside]
  have fixesOutside (amp : ℝ) (point : Vec 3) (outside : point ∉ carrier) :
      motion (amp, point) = point := by
    by_cases member : point ∈ chart
    · obtain ⟨site, inside, rfl⟩ := member
      have speedZero := speedOff site (fun coreMem => outside ⟨site, coreMem, rfl⟩)
      rw [onRay amp site inside]
      simp [shift, speedZero]
    · exact if_neg member
  refine ⟨motion, ?_, ?_, ⟨carrier, carrierCompact, ?_, fixesOutside⟩, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro arg
    by_cases member : arg.2 ∈ chart
    · have coordsInside : read arg.2 ∈ openTube := by
        obtain ⟨site, inside, same⟩ := member
        rwa [← same, leftInv inside]
      have coordsSmooth : ContDiffAt ℝ Round.smoothOrder (fun arg : ℝ × Vec 3 => read arg.2) arg :=
        (readSmooth.contDiffAt (imageOpen.mem_nhds member)).comp arg contDiffAt_snd
      have shiftedSmooth : ContDiffAt ℝ Round.smoothOrder
          (fun arg : ℝ × Vec 3 => shift (arg.1, read arg.2)) arg :=
        shiftSmooth.contDiffAt.comp arg (contDiffAt_fst.prodMk coordsSmooth)
      have localSmooth : ContDiffAt ℝ Round.smoothOrder inChart arg :=
        (raySmooth (shift (arg.1, read arg.2)) coordsInside.1.2).comp arg shiftedSmooth
      apply localSmooth.congr_of_eventuallyEq
      filter_upwards [(imageOpen.preimage (continuous_snd :
        Continuous (Prod.snd : ℝ × Vec 3 → Vec 3))).mem_nhds member] with other inside
      exact if_pos inside
    · have outside : arg.2 ∉ carrier := fun inside => member (carrierChart inside)
      apply (contDiffAt_snd : ContDiffAt ℝ Round.smoothOrder (Prod.snd : ℝ × Vec 3 → Vec 3) arg
        ).congr_of_eventuallyEq
      filter_upwards [(carrierCompact.isClosed.isOpen_compl.preimage (continuous_snd :
        Continuous (Prod.snd : ℝ × Vec 3 → Vec 3))).mem_nhds outside] with other off
      exact fixesOutside other.1 other.2 off
  · intro point
    by_cases member : point ∈ chart
    · obtain ⟨site, inside, rfl⟩ := member
      rw [onRay 0 site inside]
      simp [shift]
    · exact if_neg member
  · rintro point ⟨site, inside, rfl⟩
    exact inBand (coreInside inside)
  · intro logq label labelMem angle inner amp
    let site : Site := ((logq, label), angle)
    have closedMem : site ∈ closedTube :=
      ⟨⟨mem_univ _, labelMem⟩, abs_le.mp (inner.trans (by norm_num : (1 / 2 ^ 23 : ℝ) ≤ 1 / 2 ^ 18))⟩
    have tubeSubset : openTube ⊆ closedTube := fun _ inside =>
      ⟨⟨inside.1.1, ⟨inside.1.2.1.le, inside.1.2.2.le⟩⟩, ⟨inside.2.1.le, inside.2.2.le⟩⟩
    change motion (amp, ray site) = ray (site.1, site.2 + amp *
      (test.val site.1 - test.val (site.1.1, -site.1.2)))
    rw [← speedInner site inner]
    change motion (amp, ray site) = ray (shift (amp, site))
    by_cases member : ray site ∈ chart
    · obtain ⟨source, inside, same⟩ := member
      have equalSite : source = site := injective (tubeSubset inside) closedMem same
      exact onRay amp site (equalSite ▸ inside)
    · have outside : site ∉ core := fun inside => member ⟨site, coreInside inside, rfl⟩
      have fixed : motion (amp, ray site) = ray site := if_neg member
      rw [fixed]
      simp [shift, speedOff site outside]

end Cartan.Proof
