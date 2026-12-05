import Cartan.Lib.FoldedLevelOrbitGradient
import Cartan.Lib.FoldedLevelMeridianAngle
import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

namespace Cartan.FoldedLevelSignedRayAngle

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Real AngularCylinder SharpContinuation Folded FoldedCenterPreparation
open FoldedSharpLevelCoordinates FoldedLevelRayMotions FoldedLevelRayCalculus FoldedLevelAngleClosure
open FoldedChamberHessianFiber FoldedLevelMeridianAngle
open scoped ContDiff

variable {data : MovingData} {rows : BandRows} {param : ℝ} {graph : LevelGraph 6} {height : Field ℝ}

private theorem label_mem {label : ℝ} (valid : label ∈ Icc (0:ℝ) (π/6)) : label ∈ labels :=
  ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩

theorem signed_read (pres : Presentation param (roundSection data rows) height graph)
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label) (hp : 0 < param)
    (rotation : Rotation) (timeNeg labelNeg : Bool) (logq label : ℝ) (valid : label ∈ Icc (0:ℝ) (π/6))
    (amplitude : ℝ) (band : |amplitude| < 1 / 2 ^ 22) :
    let pos := chart (sectionSlice (roundSection data rows)) (place rotation labelNeg) param (polarity timeNeg) logq label amplitude
    pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ potential graph pos = polarity labelNeg * height logq label := by
  have inside : polarity labelNeg * label ∈ labels := by
    cases labelNeg
    · simpa [polarity] using label_mem valid
    · change -(π/6) ≤ _ ∧ _ ≤ π/6
      simp only [polarity, ite_true, neg_one_mul]
      exact ⟨neg_le_neg valid.2,by linarith [valid.1,Real.pi_pos]⟩
  have oddEq : height logq (polarity labelNeg * label) = polarity labelNeg * height logq label := by
    cases labelNeg <;> simp [polarity,odd logq label (label_mem valid)]
  have ha : |polarity labelNeg * amplitude| < 1 / 2 ^ 22 := by rwa [abs_mul, polarity_abs, one_mul]
  have ht : |polarity timeNeg * clock param logq| = stripTime param (exp logq) := by
    rw [abs_mul,polarity_abs,one_mul,abs_of_pos (clock_pos hp logq)]; rfl
  have read := pres.on_ray logq _ inside _ ha rotation _ ht
  rw [signed_orbit data rows rotation labelNeg logq label amplitude] at read
  refine ⟨read.1,read.2.1,?_⟩
  dsimp only [potential,chart]
  rw [read.2.2.1,read.2.2.2,oddEq]
  ring

private theorem sign_rep (value : ℝ) : ∃ negative : Bool, polarity negative * |value| = value := by
  by_cases pos : 0 ≤ value
  · exact ⟨false,by simp [polarity,abs_of_nonneg pos]⟩
  · exact ⟨true,by simp [polarity,abs_of_neg (lt_of_not_ge pos)]⟩

private theorem fixed_label_cont {field : Field (Vec 3)} {logq label : ℝ}
    (cont : ContinuousAt (Function.uncurry field) (logq,label)) : ContinuousAt (field logq) label :=
  cont.comp (f := fun z : ℝ => (logq,z)) (continuousAt_const.prodMk continuousAt_id)

private theorem chart_label_cont (points : Field (Vec 3)) (embed : Vec 3 →ₗᵢ[ℝ] Vec 6)
    (param timeSign logq label amp : ℝ) (centerCont : ContinuousAt (points logq) label)
    (normalCont : ContinuousAt (sliceNormal points logq) label) :
    ContinuousAt (fun angle => chart points embed param timeSign logq angle amp) label := by
  have parallelCont : ContinuousAt (fun angle => parallelSlice points logq angle amp) label :=
    (centerCont.const_smul (cos amp)).add (normalCont.const_smul (sin amp))
  exact continuousAt_const.prodMk (embed.continuous.continuousAt.comp (f := fun z => parallelSlice points logq z amp) parallelCont)

theorem ray_discrepancy (hp : 0 < param) (tube : BufferedTube data param)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (budget : ∀ logq label, label ∈ Ioo (0:ℝ) (π/6) → (dataAt (sectionSlice (roundSection data rows)) param logq label).WithinBudget)
    (pres : Presentation param (roundSection data rows) height graph)
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (jet : ClosedJet param (roundSection data rows) height) (logq label : ℝ) (valid : label ∈ labels)
    (amplitude : ℝ) (small : |amplitude| ≤ 1 / 2 ^ 23) (rotation : Rotation) (time : ℝ)
    (clockEq : |time| = stripTime param (exp logq)) :
    length (discrepancy graph (time,orbitRay (roundSection data rows) rotation logq label amplitude)) ≤ 1 / 4 := by
  let points := sectionSlice (roundSection data rows)
  obtain ⟨timeNeg,timeEq⟩ := sign_rep time
  obtain ⟨labelNeg,labelEq⟩ := sign_rep label
  let embed := place rotation labelNeg
  let timeSign := polarity timeNeg
  let amp := polarity labelNeg * amplitude
  have small' : |amp| ≤ 1 / 2 ^ 23 := by simpa [amp, abs_mul, polarity_abs] using small
  have band := small'.trans_lt (by norm_num : (1:ℝ)/2^23 < 1/2^22)
  have mag : |label| ∈ Icc (0:ℝ) (π/6) := ⟨abs_nonneg _,abs_le.mpr valid⟩
  change |time| = clock param logq at clockEq
  have timeReal : timeSign * clock param logq = time := by rw [← clockEq]; exact timeEq
  have ht : time ≠ 0 := by
    intro hz
    have h := clock_pos hp logq
    rw [hz,abs_zero] at clockEq
    exact h.ne' clockEq.symm
  have doubleSign : polarity labelNeg * amp = amplitude := by cases labelNeg <;> simp [amp,polarity]
  have pointEq : chart points embed param timeSign logq |label| amp =
      (time,orbitRay (roundSection data rows) rotation logq label amplitude) := by
    change (timeSign * clock param logq, place rotation labelNeg (parallelSlice points logq |label| amp)) = _
    rw [timeReal, ← signed_orbit data rows rotation labelNeg logq |label| amp, labelEq, doubleSign]
  rw [← pointEq]
  let sample := fun angle => chart points embed param timeSign logq angle amp
  have pointInfo := signed_read pres odd hp rotation timeNeg labelNeg logq |label| mag amp band
  have posDiff := (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq (label_mem mag)).1.continuousAt
  have normDiff := (FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq (label_mem mag)).1.continuousAt
  have curve : ContinuousAt sample |label| := chart_label_cont points embed param timeSign logq |label| amp
    (fixed_label_cont (field := points) posDiff) (fixed_label_cont (field := sliceNormal points) normDiff)
  have cont := (discrepancy_continuous graph (point := sample |label|) pointInfo.1).comp (f := sample) curve
  have closureMem : |label| ∈ closure (Ioo (0:ℝ) (π/6)) := by rw [closure_Ioo (by linarith [Real.pi_pos] : (0:ℝ) ≠ π/6)]; exact mag
  apply ContinuousWithinAt.closure_le closureMem cont.continuousWithinAt continuousWithinAt_const
  intro angle ha
  have interior : angle ∈ Icc (0:ℝ) (π/6) := ⟨ha.1.le,ha.2.le⟩
  have read : Reads points embed param timeSign (polarity labelNeg) height graph := fun xx zz hz aa hb =>
    signed_read pres odd hp rotation timeNeg labelNeg xx zz ⟨hz.1.le,hz.2.le⟩ aa hb
  have info := read logq angle ha amp band
  have angRange := FoldedLevelOrbitGradient.angular_range pres rotation labelNeg (parallelSlice points logq angle amp)
    (timeReal.symm ▸ ht) info.1 info.2.1
  have smooth := (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq (label_mem interior)).1
  have nearLabels : ∀ᶠ arg : ℝ × ℝ in 𝓝 (logq,angle), arg.2 ∈ Ioo (0:ℝ) (π/6) :=
    continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ha)
  have frame := FoldedContactRegularFrame.of_regular (points := points) (site := (logq,angle)) param (smooth.of_le (by simp)) (nearLabels.mono fun arg hv =>
    (FoldedEndpointAngularFrame.log_slice tube smoothRows buffer arg.1 (label_mem ⟨hv.1.le,hv.2.le⟩)).2)
    (FoldedEndpointAngularFrame.log_immersed buffer logq (label_mem interior))
  exact read_angle hp (polarity_abs timeNeg) (polarity_abs labelNeg) read ha small' frame (budget logq angle ha) jet angRange

end Cartan.FoldedLevelSignedRayAngle
