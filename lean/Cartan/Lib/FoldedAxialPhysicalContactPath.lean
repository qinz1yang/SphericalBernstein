import Cartan.Lib.FoldedAxialBarrierContact
import Cartan.Proof.folded_contact_euler_normal_speed

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedAxialPhysicalContactPath

open Folded FoldedCenterPreparation SharpContinuation FoldedAxialBarrierContact FoldedContactNormalVariation

def approach (site : ℝ × ℝ) (step : ℝ) : ℝ × ℝ :=
  (site.1 + step * (3 / 8 - site.1), (1 - step) * site.2)

theorem regular_approach {site : ℝ × ℝ} {value : ℝ × ℝ → ℝ} {amp : ℝ} (support : Supports value amp site) :
    ∀ᶠ step in 𝓝[>] (0 : ℝ), let pos := approach site step
      site.1 < pos.1 ∧ pos.1 ∈ Ioo (0 : ℝ) (3 / 8) ∧ pos.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) := by
  have upper : ∀ᶠ step in 𝓝[>] (0 : ℝ), step < 1 := (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, upper] with step low high
  change 0 < step at low
  obtain ⟨rlo,rhi⟩ := support.1
  obtain ⟨zlo,zhi⟩ := support.2.1
  have rad := mul_pos low (sub_pos.mpr rhi)
  have rad' := mul_pos (sub_pos.mpr high) (sub_pos.mpr rhi)
  refine ⟨by dsimp [approach]; linarith, ⟨by dsimp [approach]; linarith,by dsimp [approach]; linarith⟩,
    mul_pos (sub_pos.mpr high) zlo, ?_⟩
  dsimp [approach]
  nlinarith [mul_pos low zlo]

theorem approach_tendsto (site : ℝ × ℝ) : Tendsto (approach site) (𝓝[>] 0) (𝓝 site) := by
  have cont : Continuous (approach site) := by unfold approach; fun_prop
  simpa [approach] using (cont.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem profile_nonneg {radius : ℝ} (lower : 0 ≤ radius) (upper : radius ≤ 3 / 8) : 0 ≤ profile radius := by
  unfold profile
  nlinarith [mul_nonneg (sub_nonneg.mpr upper) (by linarith : 0 ≤ 3 / 8 + radius)]

def physicalEuler (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ) (time label : ℝ) : ℝ :=
  signedSpeedDensity (parameter dim) sectionMap height time label * graphTrace dim sectionMap height time label

theorem witness_of_physical_limit {data : MovingData} {dim : ℕ} (large : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) {rows : BandRows} (cap : SmoothCapRows (fittedRows data (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} (smooth : ChamberSmooth height)
    (closed : ClosedJet (parameter dim) (roundSection data rows) height) {value : ℝ × ℝ → ℝ} (extension : ExtendsHeight height value)
    {amp : ℝ} {site : ℝ × ℝ} (support : Supports value amp site) {limit : ℝ} (order : limit ≤ 0)
    (physical : Tendsto (fun step => let pos := approach site step
      let trace := physicalEuler dim (roundSection data rows)
      amp * (trace height (Real.log pos.1) pos.2 - trace (trial amp) (Real.log pos.1) pos.2)) (𝓝[>] 0) (𝓝 limit))
    {slack : ℝ} (positive : 0 < slack) :
    let trace := contactTrace (sectionSlice (roundSection data rows)) (parameter dim)
    ∃ time label, regular time label ∧ dist (Real.exp time,label) site < slack ∧
      amp * (trace height time label - trace (trial amp) time label) < slack := by
  intro trace
  have neighborhood := regular_approach support
  have converges := approach_tendsto site
  have domain : Tendsto (approach site) (𝓝[>] 0) (𝓝[collar] site) := tendsto_nhdsWithin_iff.mpr
    ⟨converges, neighborhood.mono fun step h => ⟨⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩⟩
  have siteIn : site ∈ collar := ⟨⟨support.1.1,support.1.2.le⟩,⟨support.2.1.1.le,support.2.1.2⟩⟩
  have labelValid {label : ℝ} (hl : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : label ∈ labels :=
    ⟨by linarith [Real.pi_pos, hl.1],hl.2.le⟩
  have baseBound : |value site| ≤ 1 / 2 ^ 23 := by
    apply le_of_tendsto (((extension.1 site siteIn).tendsto.comp domain).abs)
    filter_upwards [neighborhood] with step hreg
    let pos := approach site step
    have er : Real.exp (Real.log pos.1) = pos.1 := Real.exp_log hreg.2.1.1
    have inBox : (Real.exp (Real.log pos.1),pos.2) ∈ collar := by
      rw [er]; exact ⟨⟨hreg.2.1.1.le,hreg.2.1.2.le⟩,⟨hreg.2.2.1.le,hreg.2.2.2.le⟩⟩
    have agrees := extension.2 _ _ inBox
    rw [er, Prod.mk.eta] at agrees
    change |value pos| ≤ _
    rw [agrees]
    exact closed.1 _ _ (labelValid hreg.2.2)
  have small := physical.eventually (gt_mem_nhds (order.trans_lt positive))
  have near := converges.eventually (Metric.ball_mem_nhds site positive)
  obtain ⟨step,hreg,close,estimate⟩ := (neighborhood.and (near.and small)).exists
  let pos := approach site step
  let time := Real.log pos.1
  have er : Real.exp time = pos.1 := Real.exp_log hreg.2.1.1
  have monotoneProfile : profile pos.1 ≤ profile site.1 := by
    unfold profile
    nlinarith [mul_nonneg (sub_nonneg.mpr hreg.1.le) (add_nonneg hreg.2.1.1.le support.1.1)]
  have bound : |trial amp time pos.2| ≤ 1 / 2 ^ 23 := by
    rw [trial, er, abs_mul, abs_of_nonneg (profile_nonneg hreg.2.1.1.le hreg.2.1.2.le)]
    rw [support.2.2.1,abs_mul,abs_of_nonneg (profile_nonneg support.1.1 support.1.2.le)] at baseBound
    exact (mul_le_mul_of_nonneg_left monotoneProfile (abs_nonneg amp)).trans baseBound
  have trialSmooth : ChamberSmooth (trial amp) := by
    change ContDiffOn ℝ ∞ (fun arg : ℝ × ℝ => amp * (1 - 4 * Real.exp arg.1 ^ 2)) _
    fun_prop
  have identity := Proof.folded_contact_euler_normal_speed data dim large tube rows cap buffer
  refine ⟨time,pos.2,⟨er.trans_le hreg.2.1.2.le,hreg.2.2⟩,?_,?_⟩
  · rw [er,Prod.mk.eta]; exact close
  · change amp * (contactTrace _ _ height time pos.2 - contactTrace _ _ (trial amp) time pos.2) < slack
    rw [identity height smooth time pos.2 hreg.2.2 (closed.1 _ _ (labelValid hreg.2.2)),
      identity (trial amp) trialSmooth time pos.2 hreg.2.2 bound]
    exact estimate

end Cartan.FoldedAxialPhysicalContactPath
