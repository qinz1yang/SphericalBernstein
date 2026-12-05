import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedContactFrameCalculus
import Cartan.Lib.FoldedBindingContactGerms

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedFocalGateSlopes

open Folded SharpContinuation FoldedBindingContactGerms FoldedCenterPreparation FoldedContactFrameCalculus

def foldedSite (site : ℝ × ℝ) := (site.1, wall - |site.2 - wall|)

theorem foldedSite_cont : Continuous foldedSite := continuous_fst.prodMk
  (continuous_const.sub ((continuous_snd.sub continuous_const).abs))

theorem at_wall (time : ℝ) : foldedSite (time, wall) = (time, wall) := by simp [foldedSite]

theorem labels_near (time : ℝ) : ∀ᶠ site in 𝓝 (time, wall), (foldedSite site).2 ∈ labels := by
  have positive : (0 : ℝ) < wall := by unfold wall; positivity
  have room : ∀ᶠ site in 𝓝 (time, wall), -wall < (foldedSite site).2 :=
    (foldedSite_cont.snd.continuousAt (x := (time,wall))).eventually_mem (Ioi_mem_nhds (by rw [at_wall]; dsimp; linarith))
  filter_upwards [room] with site hs using ⟨hs.le, sub_le_self _ (abs_nonneg _)⟩

theorem reflected_cont {height : Field ℝ} (cont : ContinuousOn (uncurry height) (univ ×ˢ labels))
    (time : ℝ) : ContinuousAt (reflectedHeight height) (time, wall) := by
  have member : (time, wall) ∈ (univ : Set ℝ) ×ˢ labels := ⟨trivial, by
    exact ⟨by dsimp [wall]; linarith [Real.pi_pos], le_rfl⟩⟩
  have limit : Tendsto foldedSite (𝓝 (time, wall)) (𝓝[univ ×ˢ labels] (time, wall)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [at_wall] using (foldedSite_cont.continuousAt (x := (time,wall))).tendsto, ?_⟩
    filter_upwards [labels_near time] with site hs using ⟨trivial, hs⟩
  change Tendsto (uncurry height ∘ foldedSite) _ (𝓝 (uncurry height (foldedSite (time,wall))))
  rw [at_wall]; exact (cont _ member).tendsto.comp limit

theorem open_agreement (height : Field ℝ) {site : ℝ × ℝ} (below : site.2 < wall) :
    reflectedHeight height =ᶠ[𝓝 site] uncurry height := by
  filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds below] with point hp
  simp [reflectedHeight, uncurry, abs_of_nonpos (sub_nonpos.mpr hp.le)]

theorem approach (time : ℝ) : Tendsto (fun label : ℝ => (time,label)) (𝓝[<] wall) (𝓝 (time,wall)) :=
  tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds

theorem interior_near : ∀ᶠ label in 𝓝[<] wall, label ∈ Ioo 0 wall := by
  have pos : (0 : ℝ) < wall := by unfold wall; positivity
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pos)) self_mem_nhdsWithin

theorem interior_diff {height : Field ℝ} (smooth : ChamberSmooth height) (time : ℝ) {label : ℝ}
    (inside : label ∈ Ioo 0 wall) : DifferentiableAt ℝ (uncurry height) (time,label) :=
  (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial,inside⟩)).differentiableAt (by simp)

theorem bounded {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection data rows) height)
    (time : ℝ) (velocity : ℝ × ℝ) : ∃ bound : ℝ, ∀ᶠ label in 𝓝[<] wall,
      |fderiv ℝ (reflectedHeight height) (time,label) velocity| ≤ bound := by
  let points := sectionSlice (roundSection data rows)
  let radius := Real.exp time
  have radPos : 0 < radius := Real.exp_pos _
  have logEq : Real.log radius = time := Real.log_exp _
  have hw : wall ∈ labels := ⟨by dsimp [wall]; linarith [Real.pi_pos], le_rfl⟩
  have ps := (FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer time hw).1
  let limit := ‖fderiv ℝ (uncurry points) (time,wall)‖ + 1
  have near : ∀ᶠ label in 𝓝[<] wall, ‖fderiv ℝ (uncurry points) (time,label)‖ < limit :=
    (approach time).eventually ((ps.continuousAt_fderiv (by simp)).norm.eventually_lt_const (by dsimp [limit, points]; linarith))
  let control := limit / radius + limit
  let timeBound := (1 / √param + 2 * control) * radius
  refine ⟨|velocity.1| * timeBound + |velocity.2| * control, ?_⟩
  filter_upwards [near, interior_near] with label hBound inside
  have hl : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have pd := ((FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer time hl).1).differentiableAt (by simp)
  have estimate (index : Fin 2) : ‖derivAxis index points time label‖ ≤ limit := by
    rw [partial_eq (site := (time,label)) pd]
    have unit : ‖axisVector index‖ = 1 := by fin_cases index <;> norm_num [axisVector, Prod.norm_def]
    simpa only [unit, mul_one] using ((fderiv ℝ (uncurry points) (time,label)).le_opNorm (axisVector index)).trans
      (mul_le_mul_of_nonneg_right hBound.le (norm_nonneg _))
  have limPos : 0 ≤ limit := by dsimp [limit]; positivity
  have scale : limit ≤ radius * control := by dsimp [control]; rw [mul_add, mul_div_cancel₀ _ radPos.ne']; linarith [mul_nonneg radPos.le limPos]
  have extra : limit ≤ control := le_add_of_nonneg_left (div_nonneg limPos radPos.le)
  have regular : 0 < ‖derivAxis 1 points time label‖ := norm_pos_iff.mpr (FoldedEndpointAngularFrame.log_immersed buffer time hl)
  have estimates := FoldedAxialRadiusSlope.partial_bounds (height := height) positive radPos inside gate
    (logEq.symm ▸ (estimate 0).trans scale) (logEq.symm ▸ (estimate 1).trans extra) (logEq.symm ▸ regular)
  rw [logEq, abs_div, abs_of_pos radPos, div_le_iff₀ radPos] at estimates
  have diff := interior_diff smooth time inside
  rw [(open_agreement height inside.2).fderiv_eq]
  let derivation := fderiv ℝ (uncurry height) (time,label)
  have split : velocity = velocity.1 • axisVector 0 + velocity.2 • axisVector 1 := by ext <;> simp [axisVector]
  calc
    |derivation velocity| = |velocity.1 * derivAxis 0 height time label + velocity.2 * derivAxis 1 height time label| := by
      conv_lhs => rw [split, map_add, map_smul, map_smul]
      rw [partial_eq diff, partial_eq diff]; rfl
    _ ≤ _ := (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left estimates.1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left estimates.2 (abs_nonneg _)))

end Cartan.FoldedFocalGateSlopes
