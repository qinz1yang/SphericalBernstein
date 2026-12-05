import Cartan.Lib.FoldedEndpointRadialWeights

noncomputable section

open Set Function
open scoped ContDiff

set_option maxHeartbeats 800000

namespace Cartan.FoldedEndpointGraphChart

open Folded FoldedCenterPreparation FoldedSlice SharpContinuation FoldedEndpointAngularFrame FoldedEndpointRadialWeights

def entry (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) := sectionMap site.1 site.2 2

def coordinates (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) := (logRadius (entry sectionMap site),site.2)

def place (param value : ℝ) (ray : Vec 3) : Vec 4 :=
  !₂[radius param value * ray 0,radius param value * ray 1,axial param value,radius param value * ray 2]

def tubeChart (param : ℝ) (sectionMap : Field (Vec 4)) (arg : (ℝ × ℝ) × ℝ) :=
  let coord := coordinates sectionMap arg.1
  place param (entry sectionMap arg.1) (parallelSlice (sectionSlice sectionMap) coord.1 coord.2 arg.2)

theorem graph_sample {param : ℝ} (sectionMap : Field (Vec 4)) (height : Field ℝ) (site : ℝ × ℝ)
    (hp : 0 < param) (unit : ‖uncurry sectionMap site‖ = 1) (inside : entry sectionMap site ∈ Ioo (0 : ℝ) 1) :
    uncurry (physicalAngularGraph param sectionMap height) site =
      tubeChart param sectionMap (site,uncurry height (coordinates sectionMap site)) :=
  graph_coordinates sectionMap height site.1 site.2 hp unit inside

theorem sample_data {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) (site : ℝ × ℝ)
    (hb : site.1 ∈ Ioo (0 : ℝ) (Real.pi/2)) (valid : site.2 ∈ labels) :
    let sectionMap := roundSection data rows
    ‖uncurry sectionMap site‖ = 1 ∧ entry sectionMap site ∈ Ioo (0 : ℝ) 1 ∧
      ContDiffAt ℝ ∞ (entry sectionMap) site := by
  have pos := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  have smooth := FoldedEndpointRegularSlice.round_smooth tube regular (site := site) (sq_pos_of_pos pos)
  exact ⟨FoldedMeridianUndilation.roundSection_unit data rows (beta := site.1) tube valid,
    source_entry buffer hb valid,(contDiffAt_piLp 2).mp smooth 2⟩

private theorem chart_regular {sectionMap : Field (Vec 4)} {site : ℝ × ℝ} {param : ℝ} (hp : 0 < param)
    (inside : entry sectionMap site ∈ Ioo (0 : ℝ) 1) (valueSmooth : ContDiffAt ℝ ∞ (entry sectionMap) site)
    (pointsSmooth : ContDiffAt ℝ ∞ (uncurry (sectionSlice sectionMap)) (coordinates sectionMap site))
    (normalSmooth : ContDiffAt ℝ ∞ (uncurry (sliceNormal (sectionSlice sectionMap))) (coordinates sectionMap site))
    (amp : ℝ) : ContDiffAt ℝ ∞ (coordinates sectionMap) site ∧ ContDiffAt ℝ ∞ (tubeChart param sectionMap) (site,amp) := by
  obtain ⟨logSmooth,axialSmooth,radiusSmooth⟩ := smooth_weights hp inside
  have coordSmooth : ContDiffAt ℝ ∞ (coordinates sectionMap) site := (logSmooth.comp site valueSmooth).prodMk contDiffAt_snd
  let base := (site,amp)
  have lift : ContDiffAt ℝ ∞ (coordinates sectionMap ∘ Prod.fst) base := coordSmooth.comp base contDiffAt_fst
  have left := pointsSmooth.comp base lift
  have right := normalSmooth.comp base lift
  let ray := fun arg : (ℝ × ℝ) × ℝ => parallelSlice (sectionSlice sectionMap)
    (coordinates sectionMap arg.1).1 (coordinates sectionMap arg.1).2 arg.2
  have raySmooth : ContDiffAt ℝ ∞ ray base := (contDiffAt_snd.cos.smul left).add (contDiffAt_snd.sin.smul right)
  have valueAt : ContDiffAt ℝ ∞ (entry sectionMap ∘ Prod.fst) base := valueSmooth.comp base contDiffAt_fst
  have rs := radiusSmooth.comp base valueAt
  have ax := axialSmooth.comp base valueAt
  have component := (contDiffAt_piLp 2).mp raySmooth
  exact ⟨coordSmooth,MovingFoldedFrameSmooth.vec4 (rs.mul (component 0)) (rs.mul (component 1)) ax (rs.mul (component 2))⟩

theorem chart_smooth {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {site : ℝ × ℝ} (hb : site.1 ∈ Ioo (0 : ℝ) (Real.pi/2)) (valid : site.2 ∈ labels) (amp : ℝ) :
    let sectionMap := roundSection data rows
    ContDiffAt ℝ ∞ (coordinates sectionMap) site ∧ ContDiffAt ℝ ∞ (tubeChart param sectionMap) (site,amp) := by
  obtain ⟨_,inside,es⟩ := sample_data tube regular buffer site hb valid
  let sectionMap := roundSection data rows
  let time := logRadius (entry sectionMap site)
  exact chart_regular (sectionMap := sectionMap) hp inside es (log_slice tube regular buffer time valid).1
    (log_normal tube regular buffer time valid).1 amp

private theorem chart_unit (sectionMap : Field (Vec 4)) (height : Field ℝ) (beta label : ℝ) {param : ℝ}
    (hp : 0 < param) (unit : ‖sectionMap beta label‖ = 1) (inside : entry sectionMap (beta,label) ∈ Ioo (0 : ℝ) 1)
    (rayUnit : let time := logRadius (entry sectionMap (beta,label));
      ‖parallelSlice (sectionSlice sectionMap) time label (height time label)‖ = 1) :
    ‖physicalAngularGraph param sectionMap height beta label‖ = 1 := by
  let value := entry sectionMap (beta,label)
  obtain ⟨_,_,_,pos⟩ := entries hp inside
  have sq : radius param value ^2 = 1 - axial param value ^2 := Real.sq_sqrt (Real.sqrt_pos.mp pos).le
  have partition : radius param value ^2 + axial param value ^2 = 1 := by linarith only [sq]
  rw [graph_coordinates sectionMap height beta label hp unit inside]
  exact weighted_unit (radius param value) (axial param value) _ rayUnit partition

theorem unit_sample {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) {beta label : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) (valid : label ∈ labels) :
    ‖physicalAngularGraph param (roundSection data rows) height beta label‖ = 1 := by
  let sectionMap := roundSection data rows
  let value := entry sectionMap (beta,label)
  let time := logRadius value
  obtain ⟨unit,inside,_⟩ := sample_data tube regular buffer (beta,label) hb valid
  have ray := parallel_unit tube regular buffer time (label := label) valid (height time label)
  dsimp only [time, value, sectionMap] at ray
  dsimp only [Function.uncurry] at unit
  apply chart_unit (roundSection data rows) height beta label hp unit inside
  dsimp only
  exact ray

theorem continuous_label {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (hc : ContinuousOn (uncurry height) (univ ×ˢ labels)) {beta : ℝ} (hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2)) :
    ContinuousOn (physicalAngularGraph param (roundSection data rows) height beta) labels := by
  let sectionMap := roundSection data rows
  let line := fun label : ℝ => (beta,label)
  have ls : Continuous line := continuous_const.prodMk continuous_id
  intro label valid
  let coord := coordinates sectionMap ∘ line
  have smooth := chart_smooth hp tube regular buffer (site := line label) hb valid (uncurry height (coord label))
  have cc : ContinuousAt coord label := smooth.1.continuousAt.comp ls.continuousAt
  have heightCont : ContinuousWithinAt (uncurry height ∘ coord) labels label :=
    (hc (coord label) ⟨trivial,valid⟩).comp cc.continuousWithinAt (fun _ ht => ⟨trivial,ht⟩)
  let input := fun arg => (line arg,uncurry height (coord arg))
  have inputCont : ContinuousWithinAt input labels label := ls.continuousAt.continuousWithinAt.prodMk heightCont
  have seen : ContinuousWithinAt (tubeChart param sectionMap ∘ input) labels label :=
    ContinuousAt.comp_continuousWithinAt (f := input) (g := tubeChart param sectionMap) smooth.2.continuousAt inputCont
  have agreement (arg : ℝ) (member : arg ∈ labels) : physicalAngularGraph param sectionMap height beta arg = tubeChart param sectionMap (input arg) := by
    obtain ⟨unit,inside,_⟩ := sample_data tube regular buffer (line arg) hb member
    have h := graph_sample sectionMap height (line arg) hp unit inside
    simpa only [Function.uncurry, line, coord, Function.comp_apply, input] using h
  exact seen.congr agreement (agreement label valid)

end Cartan.FoldedEndpointGraphChart
