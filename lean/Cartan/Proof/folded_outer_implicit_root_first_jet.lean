import Cartan.Spec.folded_outer_implicit_root_first_jet
import Cartan.Lib.FoldedOuterRootCompactness
import Cartan.Lib.CompactScalarRootJet

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterMeridian FoldedGateNormalChart
open FoldedOuterRootSites FoldedOuterRootCompactness OuterRootTubeCoordinates CompactScalarRootJet

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem folded_outer_implicit_root_first_jet : Cartan.Spec.folded_outer_implicit_root_first_jet := by
  intro moving dim dimension param tube rows caps sectionMap buffer base height normal presented signed cut cutPos transverse tolerance tolerancePos
  have paramPos : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis]
  let place := FoldedOuterRootSites.chart moving rows param axis
  let domain := logZone dim cut ×ˢ labels
  let chamber := logZone dim cut ×ˢ Ioo (0 : ℝ) (Real.pi / 6)
  let old := fun site : Site => (expSite site, uncurry height site)
  have baseClosed : IsClosed (Round.inSpace base) := (signed.closed.2.1.image continuous_subtype_val).isClosed
  obtain ⟨carrier, compact, onBase, covers⟩ := compact_sites paramPos cutPos tube caps buffer unit presented baseClosed
  obtain ⟨width, widthPos, foot, distance, coords⟩ := exists_coordinates signed.closed signed.unit
  let distanceMap := distance ∘ place
  let footMap := foot ∘ place
  have zeroSmall : |(0 : ℝ)| < width := by simpa using widthPos
  have regular (point : Input) (label : point.1.2 ∈ labels) (member : place point ∈ Round.inSpace base) :
      ContDiffAt ℝ ∞ distanceMap point ∧ ContDiffAt ℝ ∞ footMap point := by
    have physical : ContDiffAt ℝ ∞ foot (place point) ∧ ContDiffAt ℝ ∞ distance (place point) := by
      simpa [Round.normalPoint] using coords.regular (place point) member 0 zeroSmall
    have smooth := chart_smooth paramPos tube caps buffer unit point label
    exact ⟨physical.2.comp point smooth, physical.1.comp point smooth⟩
  obtain ⟨lower, lowerPos, cross⟩ := transverse
  obtain ⟨size, sizePos, slopeBound⟩ := uniform_slope compact
    (fun point member => regular point (onBase point member).1 (onBase point member).2) lowerPos tolerancePos
  let radius := min size width
  refine ⟨radius, lt_min sizePos widthPos, ?_⟩
  intro offset offsetSmooth jet image invariance angle reads close
  have offsetSmall (point) (member : point ∈ Round.inSpace base) : |offset point| < width := by
    have bound := jet 0 (by decide) point member
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at bound
    exact bound.trans_le (min_le_right _ _)
  have offsetJet (point) (member : point ∈ Round.inSpace base) : ‖fderiv ℝ offset point‖ < size := by
    have bound := jet 1 (by decide) point member
    rw [norm_iteratedFDeriv_one] at bound
    exact bound.trans_le (min_le_left _ _)
  have continuous : ContinuousOn (uncurry angle) domain := read_continuous paramPos tube caps buffer unit
    (closed_graph signed.closed signed.unit offsetSmooth.continuous) invariance reads
  let current := fun site : Site => (expSite site, uncurry angle site)
  let equation := fun arg : Input => distanceMap arg - offset (footMap arg)
  have newData (site : Site) (valid : site ∈ domain) :
      footMap (current site) ∈ Round.inSpace base ∧ equation (current site) = 0 ∧
      ContDiffAt ℝ ∞ distanceMap (current site) ∧ ContDiffAt ℝ ∞ footMap (current site) := by
    have onImage : place (current site) ∈ Round.inSpace image :=
      (read_membership (site := site) (cut := cut) (angle := angle) paramPos tube buffer unit invariance reads valid
        (reads _ valid.1 _ valid.2).1).mpr rfl
    obtain ⟨point, onGraph, located⟩ := onImage
    obtain ⟨source, member, placed⟩ := onGraph
    have same : place (current site) = Round.normalPoint source (normal source) (offset source) := located.symm.trans placed.symm
    obtain ⟨footEq, distEq⟩ := coords.reads source member _ (offsetSmall _ member) 1 zero_lt_one
    simp only [one_smul] at footEq distEq
    have footVal : footMap (current site) = source := (congrArg foot same).trans footEq
    have distVal : distanceMap (current site) = offset source := (congrArg distance same).trans distEq
    have physical := coords.regular source member _ (offsetSmall _ member)
    rw [← same] at physical
    have smooth := chart_smooth paramPos tube caps buffer unit (current site) valid.2
    exact ⟨footVal.symm ▸ member, sub_eq_zero.mpr (distVal.trans (congrArg offset footVal).symm),
      physical.2.comp _ smooth, physical.1.comp _ smooth⟩
  have oldZero (site : Site) (valid : site ∈ domain) : distanceMap (old site) = 0 := by
    have member : place (old site) ∈ Round.inSpace base := (onBase _ (covers site valid)).2
    change distance (place (old site)) = 0
    simpa only [Round.normalPoint, Real.cos_zero, Real.sin_zero, zero_smul, one_smul, add_zero] using
      (coords.reads (place (old site)) member 0 zeroSmall 1 zero_lt_one).2
  have result (site : Site) (inside : site ∈ chamber) :
      ContDiffAt ℝ ∞ (uncurry angle) site ∧
      |derivAxis 0 angle site.1 site.2 - derivAxis 0 height site.1 site.2| ≤ Real.exp site.1 * tolerance ∧
      |derivAxis 1 angle site.1 site.2 - derivAxis 1 height site.1 site.2| ≤ tolerance := by
    have near := chamber_near paramPos inside
    have valid : site ∈ domain := by simpa only [log_expSite] using near.self_of_nhds.2
    obtain ⟨footMember, _, newDist, newFoot⟩ := newData site valid
    have newSmooth : ContDiffAt ℝ ∞ equation (current site) := newDist.sub (offsetSmooth.contDiffAt.comp (current site) newFoot)
    let error := fderiv ℝ offset (footMap (current site))
    have linear : fderiv ℝ equation (current site) = fderiv ℝ distanceMap (current site) - error.comp (fderiv ℝ footMap (current site)) := by
      change fderiv ℝ (distanceMap - offset ∘ footMap) _ = _
      rw [fderiv_sub (newDist.differentiableAt (by simp)) ((offsetSmooth.differentiable (by simp) _).comp _ (newFoot.differentiableAt (by simp))),
        fderiv_comp _ (offsetSmooth.differentiable (by simp) _) (newFoot.differentiableAt (by simp))]
    have previous : lower ≤ |fderiv ℝ distanceMap (old site) (0, 1)| := by
      rw [show fderiv ℝ distanceMap (old site) (0, 1) = _ from
        transverse_differential paramPos tube caps buffer unit presented signed widthPos coords site valid.2]
      exact cross _ valid.1 _ valid.2 axis unit
    let shift := uncurry angle site - uncurry height site
    have shiftSmall : |shift| ≤ size := (close site.1 valid.1 site.2 valid.2).trans (min_le_left _ _)
    have step : old site + (0, shift) = current site := by simp [old, current, shift, Prod.mk_add_mk]
    have bound := slopeBound (old site) (covers site valid) shift shiftSmall error (offsetJet _ footMember) previous
    change (fderiv ℝ distanceMap (old site + (0, shift)) - error.comp (fderiv ℝ footMap (old site + (0, shift)))) (0, 1) ≠ 0 ∧
      ‖slope (fderiv ℝ distanceMap (old site + (0, shift)) - error.comp (fderiv ℝ footMap (old site + (0, shift)))) -
        slope (fderiv ℝ distanceMap (old site))‖ < tolerance at bound
    rw [step, ← linear] at bound
    have oldLevel : ∀ᶠ arg in 𝓝 (expSite site), distanceMap (arg, (uncurry height ∘ logSite) arg) = 0 := by
      filter_upwards [near] with arg hv
      simpa only [old, exp_logSite hv.1, comp_apply] using oldZero (logSite arg) hv.2
    have newLevel : ∀ᶠ arg in 𝓝 (expSite site), equation (arg, (uncurry angle ∘ logSite) arg) = 0 := by
      filter_upwards [near] with arg hv
      simpa only [current, exp_logSite hv.1, comp_apply] using (newData (logSite arg) hv.2).2.1
    have prevReg := (regular _ valid.2 (onBase _ (covers site valid)).2).1
    have heightC : ContinuousOn (uncurry height) domain := presented.continuousHeight.mono (prod_mono (subset_univ _) Subset.rfl)
    have hjet := smooth_first_jet (center := expSite site) (height := uncurry height ∘ logSite) (equation := distanceMap)
      (by simpa only [old, comp_apply, log_expSite] using prevReg) (read_continuousAt paramPos inside heightC) oldLevel
      (by simpa only [old, comp_apply, log_expSite] using (abs_pos.mp (lowerPos.trans_le previous)))
    have ajet := smooth_first_jet (center := expSite site) (height := uncurry angle ∘ logSite) (equation := equation)
      (by simpa only [current, comp_apply, log_expSite] using newSmooth) (read_continuousAt paramPos inside continuous) newLevel
      (by simpa only [current, comp_apply, log_expSite] using bound.1)
    apply log_jet site ajet.1 hjet.1
    rw [ajet.2, hjet.2]
    simpa only [old, current, comp_apply, log_expSite] using bound.2
  exact ⟨continuous, fun site inside => (result site inside).1.contDiffWithinAt,
    fun time valid label inside => (result (time, label) ⟨valid, inside⟩).2⟩

end Cartan.Proof
