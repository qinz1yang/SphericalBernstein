import Cartan.Lib.AxialFocalWeightedEuler
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedAxialRadiusSlope
import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.AxialFocalCollarGerms

open AxialFocalWeightedEuler FoldedAxialBarrierContact Folded SharpContinuation FoldedCenterPreparation

instance positiveStepsNeBot : positiveSteps.NeBot := inferInstanceAs (𝓝[>] (0 : ℝ)).NeBot

def window : Set Plane := {point | |point.1| < 3 / 8 ∧ |point.2| < wall}

def quadrant : Set Plane := Ioo (0 : ℝ) (3 / 8) ×ˢ Ioo (0 : ℝ) wall

theorem window_open : IsOpen window :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)

theorem coordinates_window {site : Plane} (member : site ∈ sites) : AxialFocalWeightedEuler.coordinates site ∈ window := by
  change |site.1| < 3 / 8 ∧ |wall - site.2| < wall
  rw [abs_of_nonneg member.1.1, abs_of_nonneg (sub_nonneg.mpr member.2.2)]
  exact ⟨member.1.2, sub_lt_self _ member.2.1⟩

theorem fold_sites {point : Plane} (inside : point ∈ window) : fold point ∈ sites :=
  ⟨⟨abs_nonneg _, inside.1⟩, sub_pos.mpr inside.2, sub_le_self _ (abs_nonneg _)⟩

theorem sites_collar {site : Plane} (inside : site ∈ sites) : site ∈ collar :=
  ⟨⟨inside.1.1, inside.1.2.le⟩, inside.2.1.le, inside.2.2⟩

theorem fold_continuous : Continuous fold :=
  continuous_fst.abs.prodMk (continuous_const.sub continuous_snd.abs)

theorem field_cont {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ window) : ContinuousAt (reflected value) point := by
  have maps : MapsTo fold window collar := fun _ hp => sites_collar (fold_sites hp)
  exact (extend.1.comp fold_continuous.continuousOn maps).continuousAt (window_open.mem_nhds inside)

theorem approach (site : Plane) : Tendsto (inward site) positiveSteps (𝓝 (AxialFocalWeightedEuler.coordinates site)) := by
  have cont : Continuous (inward site) := (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  simpa [inward, AxialFocalWeightedEuler.coordinates] using (cont.tendsto 0).mono_left (show positiveSteps ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)

theorem inward_quadrant {site : Plane} (member : site ∈ sites) : ∀ᶠ step in positiveSteps, inward site step ∈ quadrant := by
  have small : ∀ᶠ step in positiveSteps, step < min (3 / 8 - site.1) site.2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min (sub_pos.mpr member.1.2) member.2.1))
  filter_upwards [small, (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ positiveSteps)] with step hs hp
  obtain ⟨hr, ht⟩ := lt_min_iff.mp hs
  change 0 < step at hp
  exact ⟨⟨add_pos_of_nonneg_of_pos member.1.1 hp, by change site.1 + step < 3 / 8; linarith⟩,
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr member.2.2) hp, by change wall - site.2 + step < wall; linarith⟩

def logSite (point : Plane) : Plane := (Real.log point.1, wall - point.2)

theorem logSite_inside {point : Plane} (inside : point ∈ quadrant) : (logSite point).2 ∈ Ioo 0 wall :=
  ⟨sub_pos.mpr inside.2.2, sub_lt_self _ inside.2.1⟩

theorem label_valid {label : ℝ} (inside : label ∈ Ioc 0 wall) : label ∈ labels :=
  ⟨by change -(Real.pi / 6) ≤ label; linarith [Real.pi_pos, inside.1], inside.2⟩

theorem field_agrees {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ quadrant) : reflected value point = uncurry height (logSite point) := by
  have member : (Real.exp (Real.log point.1), wall - point.2) ∈ collar := by
    rw [Real.exp_log inside.1.1]
    exact ⟨Ioo_subset_Icc_self inside.1, Ioo_subset_Icc_self (logSite_inside inside)⟩
  simpa only [reflected, fold, logSite, uncurry, abs_of_pos inside.1.1, abs_of_pos inside.2.1,
    Real.exp_log inside.1.1] using extend.2 _ _ member

theorem height_bound {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {value : Plane → ℝ}
    (gate : ClosedJet param sectionMap height) (extend : ExtendsHeight height value)
    {site : Plane} (member : site ∈ sites) : |reflected value (AxialFocalWeightedEuler.coordinates site)| ≤ 1 / 2 ^ 23 := by
  apply le_of_tendsto (((field_cont extend (coordinates_window member)).tendsto.comp (approach site)).abs)
  filter_upwards [inward_quadrant member] with step inside
  change |reflected value (inward site step)| ≤ _
  rw [field_agrees extend inside]
  exact gate.1 _ _ (label_valid ⟨(logSite_inside inside).1, (logSite_inside inside).2.le⟩)

private theorem field_derivative {height : Field ℝ} {value : Plane → ℝ} (extend : ExtendsHeight height value)
    (smooth : ChamberSmooth height) {point : Plane} (inside : point ∈ quadrant) :
    DifferentiableAt ℝ (reflected value) point ∧ ∀ velocity : Plane,
      fderiv ℝ (reflected value) point velocity = velocity.1 *
        (derivAxis 0 height (logSite point).1 (logSite point).2 / point.1) -
        velocity.2 * derivAxis 1 height (logSite point).1 (logSite point).2 := by
  have good : DifferentiableAt ℝ (uncurry height) (logSite point) :=
    (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, logSite_inside inside⟩)).differentiableAt (by simp)
  have logD := (Real.hasDerivAt_log inside.1.1.ne').hasFDerivAt.comp point (hasFDerivAt_fst (𝕜 := ℝ) (p := point))
  have labelD := (hasFDerivAt_const (𝕜 := ℝ) wall point).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := point))
  have rate := good.hasFDerivAt.comp point (logD.prodMk labelD)
  have agree : reflected value =ᶠ[𝓝 point] uncurry height ∘ logSite := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside] with other hp using field_agrees extend hp
  have derivative := rate.congr_of_eventuallyEq agree
  refine ⟨derivative.differentiableAt, fun velocity => ?_⟩
  rw [derivative.fderiv]
  let linear := fderiv ℝ (uncurry height) (logSite point)
  change linear (velocity.1 * point.1⁻¹, 0 - velocity.2) = _
  have split : (velocity.1 * point.1⁻¹, 0 - velocity.2) =
      (velocity.1 * point.1⁻¹) • FoldedContactFrameCalculus.axisVector 0 +
      (-velocity.2) • FoldedContactFrameCalculus.axisVector 1 := by
    ext <;> simp [FoldedContactFrameCalculus.axisVector]
  rw [split, map_add, map_smul, map_smul, FoldedContactFrameCalculus.partial_eq good 0,
    FoldedContactFrameCalculus.partial_eq good 1]
  change _ * linear _ + _ * linear _ = _
  ring

theorem inward_derivatives {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} {value : Plane → ℝ}
    (extend : ExtendsHeight height value) (smooth : ChamberSmooth height)
    (gate : ClosedJet param (roundSection data rows) height) {site : Plane} (member : site ∈ sites) :
    (∀ᶠ step in positiveSteps, DifferentiableAt ℝ (reflected value) (inward site step)) ∧
    ∀ velocity : Plane, ∃ bound : ℝ, ∀ᶠ step in positiveSteps,
      |fderiv ℝ (reflected value) (inward site step) velocity| ≤ bound := by
  refine ⟨(inward_quadrant member).mono fun _ inside => (field_derivative extend smooth inside).1, ?_⟩
  obtain ⟨bound, _, bounded⟩ := FoldedAxialRadiusDerivatives.derivative_bounds tube rows cap buffer
  intro velocity
  refine ⟨|velocity.1| * (1 / √param + 2 * bound) + |velocity.2| * bound, ?_⟩
  filter_upwards [inward_quadrant member] with step inside
  let point := inward site step
  have angle := logSite_inside inside
  obtain ⟨radial, angular, regular⟩ := bounded point.1 ⟨inside.1.1, inside.1.2.trans (by norm_num)⟩ _ angle
  have estimates := FoldedAxialRadiusSlope.partial_bounds positive inside.1.1 angle gate radial angular regular
  rw [(field_derivative extend smooth inside).2]
  exact (abs_sub _ _).trans (by
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left estimates.1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left estimates.2 (abs_nonneg _)))

end Cartan.AxialFocalCollarGerms
