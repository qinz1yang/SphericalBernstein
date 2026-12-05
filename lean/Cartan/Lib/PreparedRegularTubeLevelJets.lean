import Cartan.Lib.RegularTubeCometricComparison
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set Filter Function Topology

namespace Cartan.PreparedRegularTubeLevelJets

open Folded FoldedCenterPreparation FoldedSquareTube FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedFrozenTubeLocalChart FoldedFrozenTubeGradient FoldedSixJetRowChart
open RegularTubeLevelCharts RegularTubeCometricComparison FoldedChamberHessianFiber
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter FineCenters)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

def Bounds (param : ℝ) (sectionMap : Field (Vec 4)) (pos : Triple) (valueBound gradientBound : ℝ) :=
  |coefficient param sectionMap pos| ≤ valueBound ∧ dualLength param sectionMap (coefficient param sectionMap) pos ≤ gradientBound

theorem fitted_bounds {data : MovingData} {dim : ℕ} (cylinder : CylinderBounds data (parameter dim))
    (pos : Triple) (valid : regular pos) (small : narrow pos) :
    Bounds (parameter dim) (Section data dim 0) pos 96 24000 := by
  let param := parameter dim
  change |tubeLevel (sectionSlice (Section data dim 0)) param (full pos)| ≤ 96 ∧
    √(quadratic (tubeMetric (sectionSlice (Section data dim 0)) param (full pos))⁻¹
      (coordinateDeriv (tubeLevel (sectionSlice (Section data dim 0)) param) (full pos))) ≤ 24000
  rw [section_zero,FoldedFittedCenterHessian.fitted_slice]
  have estimates := (cylinder.metric (pos 0) (pos 1) (pos 2) valid (small.le.trans (by norm_num))).2.2.2.2
  exact ⟨estimates.1.le, Real.sqrt_le_iff.mpr ⟨by norm_num, estimates.2.le⟩⟩

theorem level_germ {first second : Field (Vec 3)} {site : ℝ × ℝ} (param : ℝ)
    (germ : uncurry first =ᶠ[𝓝 site] uncurry second) (coord : Coords 6) (atSite : (coord 0,coord 1) = site) :
    tubeLevel first param coord = tubeLevel second param coord := by
  subst site
  have entries := (FoldedHessianMeridianJet.entries_germ param germ).self_of_nhds
  let eval := fun (curv : Fin 4 → ℝ) (speed slope : ℝ) =>
    (if coord 2 = 0 then 1 else Real.tan (coord 2) / coord 2) *
      ((∑ index, (1 + curv index ^ 2) / (1 - curv index * Real.tan (coord 2))) +
        slope ^ 2 / ((1 + speed ^ 2) * (1 - curv 0 * Real.tan (coord 2))))
  let fiber := fun pts => dataAt pts param (coord 0) (coord 1)
  change eval (fiber first).curv (fiber first).speed (fiber first).gradient =
    eval (fiber second).curv (fiber second).speed (fiber second).gradient
  rw [show (fiber first).curv = (fiber second).curv from curvature_germ germ param,
    show (fiber first).speed = (fiber second).speed from congrFun entries 2,
    show (fiber first).gradient = (fiber second).gradient from congrFun entries 4]

theorem cap_bounds {data : MovingData} {dim : ℕ} (tube : BufferedTube data (parameter dim))
    (cylinder : CylinderBounds data (parameter dim)) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    (pos : Triple) (valid : regular pos) (small : narrow pos)
    (outside : FoldedSlice.targetLevel (pos 0) ∉ SquarePerturbedCapLevels.middleLevels data (parameter dim)) :
    Bounds (parameter dim) (roundSection data rows) pos 96 24000 := by
  let param := parameter dim
  let actual := sectionSlice (roundSection data rows)
  let reference := sectionSlice (fitted data param)
  have germ : uncurry actual =ᶠ[𝓝 (pos 0,pos 1)] uncurry reference := cap_slice tube caps buffer.radial outside
  have proj : ContinuousAt (fun coord : Coords 6 => (coord 0,coord 1)) (full pos) := by fun_prop
  have equal : tubeLevel actual param =ᶠ[𝓝 (full pos)] tubeLevel reference param := by
    filter_upwards [proj.tendsto (eventually_eventually_nhds.mpr germ)] with coord nearby
    exact level_germ param nearby coord rfl
  have met := metric_germ (pos := pos) germ param
  have ref := fitted_bounds cylinder pos valid small
  rw [section_zero] at ref
  change |tubeLevel actual param (full pos)| ≤ 96 ∧ √(quadratic (tubeMetric actual param (full pos))⁻¹
    (coordinateDeriv (tubeLevel actual param) (full pos))) ≤ 24000
  rw [met,coord_germ equal,equal.self_of_nhds]
  exact ref

theorem local_bounds {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1/2^22) :
    ∀ᶠ arg : Joint in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) → regular arg.2 → narrow arg.2 →
      Bounds (parameter dim) (Section data dim arg.1) arg.2 97 24001 := by
  obtain ⟨value,smooth,reads⟩ := coefficient_chart dimension tube cylinder label small
  obtain ⟨length,lc,measures⟩ := compare (model := coefficient (parameter dim)) dimension tube cylinder label small smooth reads
  let origin : Joint := (0,pos)
  let freeze := fun arg : Joint => ((0:Parameter),arg.2)
  have fc : ContinuousAt freeze origin := continuousAt_const.prodMk continuousAt_snd
  have vc := smooth.continuousAt.abs
  have closeVal : ∀ᶠ arg in 𝓝 origin, |value arg| - |value (freeze arg)| < 1 :=
    (vc.sub (vc.comp (f := freeze) fc)).eventually (gt_mem_nhds (by simp [freeze]))
  have closeLength : ∀ᶠ arg in 𝓝 origin, length arg - length (freeze arg) < 1 :=
    (lc.sub (lc.comp (f := freeze) fc)).eventually (gt_mem_nhds (by simp [freeze]))
  have zeroBuffer : SectionBuffer (Section data dim 0) := section_zero data dim ▸ FoldedCapRowCurvatureControl.fitted_section_buffer tube
  filter_upwards [closeVal,closeLength,reads,fc.tendsto reads,measures,fc.tendsto measures] with arg dv dl here there gradHere gradThere buffer valid narrow
  have fitted := fitted_bounds cylinder arg.2 valid narrow
  have realSize := (gradHere buffer valid narrow).1
  have fittedSize := (gradThere zeroBuffer valid narrow).2 rfl
  rw [here buffer valid narrow,there zeroBuffer valid narrow] at dv
  rw [← fittedSize] at dl
  change |coefficient _ _ _| - |coefficient _ (Section data dim 0) arg.2| < 1 at dv
  change length arg - dualLength _ (Section data dim 0) _ arg.2 < 1 at dl
  exact ⟨by linarith only [dv,fitted.1],by linarith only [dl,realSize,fitted.2]⟩

theorem prepared (data : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim)) :
    FineCenters data dim (fun rows _ => SectionBuffer (roundSection data rows) ∧ ∀ pos : Triple,
      regular pos → narrow pos → Bounds (parameter dim) (roundSection data rows) pos 97 24001) := by
  let param := parameter dim
  let levels := SquarePerturbedCapLevels.middleLevels data param
  let times := FoldedHessianMeridianUniform.logTime '' levels
  have desc := FoldedRadialRowSection.fitted_descent tube
  have logCont : ContinuousOn FoldedHessianMeridianUniform.logTime levels := by
    intro square hs
    obtain ⟨lo,hi⟩ := SquarePerturbedCapLevels.levels_interior desc hs
    apply ContinuousAt.continuousWithinAt
    unfold FoldedHessianMeridianUniform.logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero lo.ne' (sub_ne_zero.mpr hi.ne'))
  have compactTimes : IsCompact times := (SquarePerturbedCapLevels.compact_levels tube).image_of_continuousOn logCont
  let intervals : Fin 3 → Set ℝ := ![times,Icc (0:ℝ) wall,Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let window : Set Triple := univ.pi intervals
  have compact : IsCompact window := isCompact_univ_pi (fun index => by
    fin_cases index
    · exact compactTimes
    · exact isCompact_Icc
    · exact isCompact_Icc)
  let holds := fun (change : Parameter) (pos : Triple) => SectionBuffer (Section data dim change) → regular pos → narrow pos →
    Bounds param (Section data dim change) pos 97 24001
  have uniform := compact.eventually_forall_of_forall_eventually (P := holds)
    (fun site hs => local_bounds dimension tube cylinder (hs 1 (mem_univ _)) (abs_le.mpr (hs 2 (mem_univ _))))
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨geomCut,hg,buffers⟩ := Proof.cartan_folded_smoothed_slice_buffer data dim dimension tube
  let cutoff := min geomCut (radius/2)
  have hc : 0 < cutoff := lt_min hg (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows data param) rows cutoff := fun band => (ready.1 band).2.2
  have buffer := buffers rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change,amount,reps⟩ := FoldedSixJetRowChart.represents_rows hc caps close
  have sectionEq : Section data dim change = roundSection data rows := by
    funext beta label
    apply SquareRoundSpatialModel.round_congr
    exact fun band => reps band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have near : dist change 0 < radius := by rw [dist_zero_right]; exact amount.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  refine ⟨buffer,?_⟩
  intro pos valid short
  by_cases middle : FoldedSlice.targetLevel (pos 0) ∈ levels
  · have inWindow : pos ∈ window := by
      intro index _
      fin_cases index
      · exact ⟨_,middle,FoldedHessianMeridianUniform.logTime_target _⟩
      · exact Ioo_subset_Icc_self valid
      · exact abs_le.mp short.le
    have good := ball (y := change) near pos inWindow (sectionEq.symm ▸ buffer) valid short
    simpa only [sectionEq] using good
  · obtain ⟨scalar,gradient⟩ := cap_bounds tube cylinder caps buffer pos valid short middle
    exact ⟨scalar.trans (by norm_num),gradient.trans (by norm_num)⟩

end Cartan.PreparedRegularTubeLevelJets
