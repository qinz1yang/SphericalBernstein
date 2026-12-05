import Cartan.Spec.folded_sharp_level_meridian_readout
import Cartan.Lib.AngularCylinderContactGeometry
import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.FoldedLevelRayCalculus
import Cartan.Lib.PhysicalChamberJets

noncomputable section

namespace Cartan.Proof

open Set Filter Topology AngularCylinder FoldedLevelRayCalculus

private theorem meridian_chart_slope {size : ℕ} {graph : LevelGraph size}
    {chart : ℝ × ℝ → Point size} {site : ℝ × ℝ} {rate : (ℝ × ℝ) →L[ℝ] Point size}
    (regular : HasFDerivAt chart rate site)
    (inside : ∀ᶠ pos in 𝓝 site, chart pos ∈ graph.carrier) (direction : ℝ × ℝ) :
    |fderiv ℝ (graph.distance ∘ chart) site direction| ≤ graph.slope (chart site) * length (rate direction) := by
  have member := inside.self_of_nhds
  have near := graph.tube_open.mem_nhds member.1
  have distanceDiff := (graph.smooth_distance.contDiffAt near).differentiableAt (by simp)
  have definingDiff := (graph.smooth_defining.contDiffAt near).differentiableAt (by simp)
  have unit : (fun pos => ‖(chart pos).2‖ ^ 2) =ᶠ[𝓝 site] fun _ => (1 : ℝ) :=
    inside.mono fun pos valid => by simp only [valid.2.1, one_pow]
  have angleRate := (ContinuousLinearMap.snd ℝ ℝ (Vec size)).hasFDerivAt.comp site regular
  have normRate := angleRate.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) site).congr_of_eventuallyEq unit)
  have orth : IsCylTangent (chart site) (rate direction) := by
    have value := DFunLike.congr_fun normRate direction
    simpa [two_smul, IsCylTangent] using value
  have zeroDef : graph.defining ∘ chart =ᶠ[𝓝 site] fun _ => (0 : ℝ) :=
    inside.mono fun _ valid => valid.2.2
  have defRate := (definingDiff.hasFDerivAt.comp site regular).unique
    ((hasFDerivAt_const (0 : ℝ) site).congr_of_eventuallyEq zeroDef)
  have normalOrth : pairing (unitNormal graph.defining (chart site)) (rate direction) = 0 := by
    rw [unitNormal, dot_smul_left, dot_grad definingDiff orth]
    rw [show fderiv ℝ graph.defining (chart site) (rate direction) = 0 from DFunLike.congr_fun defRate direction, mul_zero]
  let projected := levelProjection graph.defining (chart site) (grad graph.distance (chart site))
  have pairingEq : pairing projected (rate direction) = fderiv ℝ (graph.distance ∘ chart) site direction := by
    dsimp only [projected, levelProjection]
    rw [dot_sub_left, dot_smul_left, normalOrth, mul_zero, sub_zero,
      pairing_tangent orth, dot_grad distanceDiff orth, (distanceDiff.hasFDerivAt.comp site regular).fderiv]
    rfl
  rw [← pairingEq]
  exact Contact.pair_abs_le projected (rate direction)

private theorem meridian_axes {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Field Target} {site : ℝ × ℝ} (regular : DifferentiableAt ℝ field.uncurry site)
    (radial angular : ℝ) : fderiv ℝ field.uncurry site (radial, angular) =
      radial • derivAxis 0 field site.1 site.2 + angular • derivAxis 1 field site.1 site.2 := by
  rw [PhysicalChamberJets.axis_eq_fderiv regular, PhysicalChamberJets.axis_eq_fderiv regular,
    ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [PhysicalChamberJets.axis]

theorem folded_sharp_level_meridian_readout : Cartan.Spec.folded_sharp_level_meridian_readout := by
  intro param positive sectionMap height graph pres band bound slopeBound logq label interior radial angular
  let site : ℝ × ℝ := (logq, label)
  let meridian : Field (Vec 3) := fun time angle =>
    parallelSlice (Folded.sectionSlice sectionMap) time angle (height time angle)
  let embed := BindingLevelRayDifferential.meridianEmbedding 1
  let chart (pos : ℝ × ℝ) : Point 6 := (clock param pos.1, embed (meridian.uncurry pos))
  have neighborhood : ∀ᶠ pos : ℝ × ℝ in 𝓝 site, pos.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds interior)
  have samples : ∀ᶠ pos in 𝓝 site, chart pos ∈ graph.carrier ∧ graph.distance (chart pos) = height.uncurry pos := by
    filter_upwards [neighborhood] with pos valid
    have labelValid : pos.2 ∈ SharpContinuation.labels := ⟨by linarith [valid.1, Real.pi_pos], valid.2.le⟩
    have data := pres.on_ray pos.1 pos.2 labelValid (height pos.1 pos.2) (band pos.1 pos.2 labelValid) 1 (clock param pos.1)
      (abs_of_pos (clock_pos positive pos.1))
    exact ⟨⟨data.1, data.2.1, data.2.2.2.trans (sub_self _)⟩, data.2.2.1⟩
  have meridianDiff : DifferentiableAt ℝ meridian.uncurry site :=
    pres.meridian_regular.differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, interior⟩)
  have timeDiff := (clock_rate positive logq).hasFDerivAt.comp site
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have angleDiff := embed.toContinuousLinearMap.hasFDerivAt.comp site meridianDiff.hasFDerivAt
  have chartDiff := timeDiff.prodMk angleDiff
  have onChart := samples.mono fun _ valid => valid.1
  have readHeight : height.uncurry =ᶠ[𝓝 site] graph.distance ∘ chart := samples.mono fun _ valid => valid.2.symm
  have distanceDiff := (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds onChart.self_of_nhds.1)).differentiableAt (by simp)
  have heightDiff : DifferentiableAt ℝ height.uncurry site :=
    (distanceDiff.comp site chartDiff.differentiableAt).congr_of_eventuallyEq readHeight
  have estimate := meridian_chart_slope (chart := chart) chartDiff onChart (radial, angular)
  rw [← readHeight.fderiv_eq, meridian_axes heightDiff, smul_eq_mul, smul_eq_mul] at estimate
  let velocity : Point 6 := (radial / timeRate param logq, embed (fderiv ℝ meridian.uncurry site (radial, angular)))
  change |_ + _| ≤ graph.slope (chart site) * length velocity at estimate
  have capped := estimate.trans (mul_le_mul_of_nonneg_right (slopeBound _ onChart.self_of_nhds) (length_nonneg velocity))
  rw [length, dot_self] at capped
  change |_ + _| ≤ bound * Real.sqrt ((radial / timeRate param logq) ^ 2 +
    ‖embed (fderiv ℝ meridian.uncurry site (radial, angular))‖ ^ 2) at capped
  rw [embed.norm_map, meridian_axes meridianDiff] at capped
  exact capped

end Cartan.Proof
