import Cartan.Lib.FoldedTestOrbitCoordinates
import Cartan.Lib.FoldedTestPackedPath

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Cartan.FoldedTestDisplacementGerms

open Folded SharpContinuation FoldedCenterPreparation FoldedSquareInverse FoldedPhysicalParallelCoordinates
open FoldedCompactChartRecovery FoldedSignedParallelCoordinates FoldedAngularReflectionLaw
open FoldedTestPackedPath FoldedTestOrbitCoordinates MeridianAngularSampling MeridianAngularFiber

set_option maxHeartbeats 1000000

theorem coordinates {dim : ℕ} {data : MovingData} {rows : BandRows} {param : ℝ}
    (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ}
    (size : ∀ site : Site, site.2 ∈ labels → |uncurry height site| ≤ 1/2^18)
    {site : Site} (inter : site.2 ∈ Ioo (0:ℝ) (Real.pi/6) ∨ -site.2 ∈ Ioo (0:ℝ) (Real.pi/6))
    {angle : Vec (dim+5)} (angleMem : angle ∈ angles dim) :
    let mer := meridian data rows param height
    let point := sample (mer site) angle
    ∃ siteOf : Vec (dim+6) → Parameter, ∃ flagOf : Vec (dim+6) → Vec (dim+5),
      (∀ᶠ target in 𝓝 point, ContDiffAt ℝ ∞ siteOf target ∧ ContDiffAt ℝ ∞ flagOf target) ∧
      ∀ᶠ target in 𝓝 point, ∀ (other : Site) (flag : Vec (dim+5)), other.2 ∈ labels → flag ∈ angles dim →
        sample (mer other) flag = target → siteOf target = input height other ∧ flagOf target = flag := by
  let mer := meridian data rows param height
  let point := sample (mer site) angle
  let pos := input height site
  let tubeMap := chart (FoldedSignedAxialSlice.signedAngular data rows)
  have valid := Ioo_subset_Icc_self (interior_label inter)
  have unit (arg : Site) (hl : arg.2 ∈ labels) := meridian_unit positive tube cap buffer height arg hl
  have axis (arg : Site) := meridian_axis (data := data) (rows := rows) positive height arg
  have gaps (arg : Site) (hl : arg.2 ∈ labels) := meridian_gaps positive buffer height arg hl (size arg hl)
  have strict (idx : Fin 3) : 0 < gap (mer site).ofLp idx := (gaps site valid idx).2 inter
  obtain ⟨read,smooth,recovers⟩ := meridian_recovery (unit site valid) (axis site).1 strict angleMem
  have atPoint : read point = mer site := recovers.self_of_nhds (mer site) angle (unit site valid)
    (axis site).1.le (fun idx => (strict idx).le) angleMem rfl
  let raw := unpack param ∘ read
  have sq (arg : Site) : (input height arg).1 ^ 2 < 1 := (timeAxis_sq arg.1).trans_lt (logSquare_mem arg.1).2
  have back (arg : Site) : unpack param (mer arg) = tubeMap (input height arg) := unpack_pack positive _ (sq arg)
  have rawAt : raw point = tubeMap pos := (congrArg (unpack param) atPoint).trans (back site)
  have merSq : (mer site 2)^2 < 1 := coordinate_sq_lt positive (sq site)
  have sqNear : ∀ᶠ target in 𝓝 point, (read target 2)^2 < 1 := by
    have eval := (EuclideanSpace.proj (2 : Fin 4)).continuous.continuousAt.comp (f := read) smooth.self_of_nhds.continuousAt
    exact (eval.pow 2).eventually_lt continuousAt_const (by change (read point 2)^2 < 1; rw [atPoint]; exact merSq)
  have rawSmooth : ∀ᶠ target in 𝓝 point, ContDiffAt ℝ ∞ raw target := by
    filter_upwards [smooth,sqNear] with target hs hb
    exact (unpack_smooth positive _ hb).comp target hs
  let radius := (timeAxis site.1 + 1)/2
  have rangeAxis := axis_inside site.1
  have small : radius < 1 := by dsimp [radius]; linarith [rangeAxis.2]
  have below : pos.1 < radius := by change timeAxis site.1 < (timeAxis site.1+1)/2; linarith [rangeAxis.2]
  have radPos : 0 < radius := (rangeAxis.1.trans below)
  have inBox : pos ∈ compactDomain radius :=
    ⟨⟨(neg_nonpos.mpr radPos.le).trans rangeAxis.1.le,below.le⟩,valid,abs_le.mp (size site valid)⟩
  obtain ⟨inverse,region,near,opened,regular,rec⟩ := recover_signed_chamber tube rows cap buffer small inBox
  change region ∈ 𝓝 (tubeMap pos) at near
  rw [← rawAt] at near
  have rawCont := rawSmooth.self_of_nhds.continuousAt
  have radiusNear : ∀ᶠ target in 𝓝 point, (raw target).1 < radius :=
    rawCont.fst.eventually_lt continuousAt_const (rawAt ▸ below)
  have regionNear := rawCont.tendsto.eventually near
  have gapContinuous (idx : Fin 3) : Continuous (fun m : Vec 4 => gap m.ofLp idx) := by fin_cases idx <;> simp [gap] <;> fun_prop
  have positiveGaps : ∀ᶠ target in 𝓝 point, ∀ idx, 0 < gap (read target).ofLp idx := eventually_all.mpr fun idx =>
    continuousAt_const.eventually_lt ((gapContinuous idx).continuousAt.comp (f := read) smooth.self_of_nhds.continuousAt) (by change 0 < gap (read point).ofLp idx; rw [atPoint]; exact strict idx)
  have positiveAx : ∀ᶠ target in 𝓝 point, 0 < read target 2 :=
    continuousAt_const.eventually_lt ((EuclideanSpace.proj (2 : Fin 4)).continuous.continuousAt.comp (f := read) smooth.self_of_nhds.continuousAt) (by change 0 < read point 2; rw [atPoint]; exact (axis site).1)
  let flagOf := fun target : Vec (dim+6) => readAngle (read target) target
  refine ⟨inverse ∘ raw, flagOf, ?_, ?_⟩
  · filter_upwards [regionNear,rawSmooth,smooth,positiveAx,positiveGaps] with target hr hs hm ha hg
    exact ⟨(regular.contDiffAt (opened.mem_nhds hr)).comp target hs,
      (readAngle_smooth ha hg target).comp (f := fun target => (read target,target)) target (hm.prodMk contDiffAt_id)⟩
  · filter_upwards [recovers,regionNear,radiusNear,positiveGaps] with target hr hregion hrad hg
    intro other flag hl hf eqn
    have value := hr (mer other) flag (unit other hl) (axis other).1.le (fun idx => (gaps other hl idx).1) hf eqn
    have decoded : raw target = tubeMap (input height other) := (congrArg (unpack param) value).trans (back other)
    rw [decoded] at hregion hrad
    have otherIn : input height other ∈ compactDomain radius :=
      ⟨⟨(neg_nonpos.mpr radPos.le).trans (axis_inside other.1).1.le,hrad.le⟩, hl, abs_le.mp (size other hl)⟩
    refine ⟨?_, ?_⟩
    · change inverse (raw target) = _
      rw [decoded]; exact rec _ otherIn hregion
    · change readAngle (read target) target = flag
      rw [value,← eqn]; exact readAngle_sample _ hf (axis other).1 (value ▸ hg)

def moved (test : chamberTests) (arg : ℝ × Parameter) : Parameter :=
  (arg.2.1, arg.2.2.1, arg.2.2.2 + arg.1 * speed test (FoldedEndpointRadialWeights.logRadius arg.2.1, arg.2.2.1))

theorem moved_input (test : chamberTests) (height : Field ℝ) (time : ℝ) (site : Site) :
    moved test (time,input height site) = input (FoldedChamberAreaPath.oddLine height test time) site := by
  simp [moved,input,log_axis,speed,reflectSite,uncurry,FoldedChamberAreaPath.oddLine]

theorem moved_smooth (test : chamberTests) (arg : ℝ × Parameter) (ha : arg.2.1 ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (moved test) arg := by
  have logSmooth : ContDiffAt ℝ ∞ FoldedEndpointRadialWeights.logRadius arg.2.1 := (FoldedEndpointRadialWeights.smooth_weights (param := 1) one_pos ha).1
  have axis : ContDiffAt ℝ ∞ (fun p : ℝ × Parameter => p.2.1) arg := contDiffAt_snd.fst
  have label : ContDiffAt ℝ ∞ (fun p : ℝ × Parameter => p.2.2.1) arg := contDiffAt_snd.snd.fst
  have loc : ContDiffAt ℝ ∞ (fun p : ℝ × Parameter => (FoldedEndpointRadialWeights.logRadius p.2.1,p.2.2.1)) arg :=
    (logSmooth.comp (f := fun p : ℝ × Parameter => p.2.1) arg axis).prodMk label
  exact axis.prodMk (label.prodMk (contDiffAt_snd.snd.snd.add (contDiffAt_fst.mul ((speed_smooth test).contDiffAt.comp arg loc))))

private theorem sample_comp {dim : ℕ} {arg : ℝ × Vec (dim+6)} (mer : ℝ × Vec (dim+6) → Vec 4)
    (flag : Vec (dim+6) → Vec (dim+5)) (hm : ContDiffAt ℝ ∞ mer arg) (hf : ContDiffAt ℝ ∞ flag arg.2) :
    ContDiffAt ℝ ∞ (fun z => sample (mer z) (flag z.2)) arg :=
  (sample_smooth dim).contDiffAt.comp (f := fun z => (mer z,flag z.2)) arg
    (hm.prodMk (hf.comp (f := Prod.snd) arg contDiffAt_snd))

theorem displacement {dim : ℕ} {data : MovingData} {rows : BandRows} {param : ℝ}
    (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ}
    (size : ∀ site : Site, site.2 ∈ labels → |uncurry height site| ≤ 1/2^18) (test : chamberTests)
    {site : Site} (member : site ∈ sites test) {angle : Vec (dim+5)} (hf : angle ∈ angles dim) (time : ℝ) :
    let mer := meridian data rows param height
    let point := sample (mer site) angle
    ∃ germ : ℝ × Vec (dim+6) → Vec (dim+6), (∀ᶠ arg in 𝓝 (time,point), ContDiffAt ℝ ∞ germ arg) ∧
      ∀ᶠ arg in 𝓝 (time,point), ∀ (other : Site) (flag : Vec (dim+5)), other.2 ∈ labels → flag ∈ angles dim →
        sample (mer other) flag = arg.2 → germ arg = sample (meridian data rows param (FoldedChamberAreaPath.oddLine height test arg.1) other) flag := by
  let mer := meridian data rows param height
  let point := sample (mer site) angle
  have interior := interior_label (sites_interior member)
  obtain ⟨read,flagOf,smooth,recovers⟩ := coordinates positive tube cap buffer size (sites_interior member) hf
  have value := (recovers.self_of_nhds site angle (Ioo_subset_Icc_self interior) hf rfl).1
  have cont := smooth.self_of_nhds.1.continuousAt
  have axisNear : ∀ᶠ target in 𝓝 point, (read target).1 ∈ Ioo (0:ℝ) 1 := cont.fst.eventually (isOpen_Ioo.mem_nhds (by change (read point).1 ∈ _; rw [show read point = _ from value]; exact axis_inside site.1))
  have labelNear : ∀ᶠ target in 𝓝 point, (read target).2.1 ∈ Ioo (-(Real.pi/6)) (Real.pi/6) :=
    cont.snd.fst.eventually (isOpen_Ioo.mem_nhds (by change (read point).2.1 ∈ _; rw [show read point = _ from value]; exact interior))
  let shift := fun arg : ℝ × Vec (dim+6) => moved test (arg.1,read arg.2)
  let pathMer := packedChart data rows param ∘ shift
  let germ := fun arg : ℝ × Vec (dim+6) => sample (pathMer arg) (flagOf arg.2)
  refine ⟨germ,?_,?_⟩
  · filter_upwards [continuous_snd.continuousAt.tendsto.eventually ((smooth.and axisNear).and labelNear)] with arg good
    obtain ⟨⟨⟨hr,hf'⟩,ha⟩,hl⟩ := good
    let p := moved test (arg.1,read arg.2)
    have axBound : p.1 ^ 2 < 1 := by
      change ((read arg.2).1)^2 < 1
      nlinarith [mul_pos (sub_pos.mpr ha.2) (by linarith [ha.1] : 0 < 1+(read arg.2).1)]
    have packed := packed_smooth positive tube cap buffer (p := p) axBound (Ioo_subset_Icc_self hl)
    have mv := (moved_smooth test (arg.1,read arg.2) ha).comp (f := fun arg : ℝ × Vec (dim+6) => (arg.1,read arg.2)) arg
      (contDiffAt_fst.prodMk (hr.comp arg contDiffAt_snd))
    have sampleMer : ContDiffAt ℝ ∞ pathMer arg := packed.comp (f := shift) arg mv
    exact sample_comp (dim := dim) (arg := arg) pathMer flagOf sampleMer hf'
  · filter_upwards [continuous_snd.continuousAt.tendsto.eventually recovers] with arg hr
    intro other flag hl ha eqn
    obtain ⟨hs,hg⟩ := hr other flag hl ha eqn
    simp only [germ,pathMer,Function.comp_apply,shift,hs,hg,moved_input,meridian]

end Cartan.FoldedTestDisplacementGerms
