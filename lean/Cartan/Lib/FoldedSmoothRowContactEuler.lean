import Cartan.Lib.FoldedEulerGraphLagrangian
import Cartan.Lib.FoldedEulerLocalModel
import Cartan.Lib.FoldedContactNormalVariation

noncomputable section

open Function Filter Set Real
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedSmoothRowContactEuler

open Folded SharpContinuation FoldedCenterPreparation FoldedContactNormalVariation FoldedGraphWindowCalibration
open PlaneParametricEulerEquation MeridianHeightJetEuler FoldedEulerGraphLagrangian PhysicalMeridianEulerEquation
open FoldedLogMeridianModel FoldedSquareInverse FoldedSmoothSquareInverse FoldedRoundSectionRegularity

set_option maxHeartbeats 1400000

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

theorem inverse_smooth_rows (data : MovingData) {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (time label : ℝ) (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) :
    ContDiffAt ℝ ∞ (uncurry (sectionBeta (roundSection data rows))) (time, label) := by
  have openLabel : label ∈ Ioo (-(Real.pi / 6)) (Real.pi / 6) := ⟨by linarith [inside.1, Real.pi_pos], inside.2⟩
  let radial := sourceAt (roundSection data rows) (logSquare time, label)
  have bounds : radial ∈ Ioo (0 : ℝ) 1 := (sourceAt_facts buffer (logSquare_mem time)
    (Ioo_subset_Icc_self openLabel)).1
  apply beta_smooth buffer time openLabel
  have rootPos := Real.sqrt_pos.mpr bounds.1
  have rootLt : √radial < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using bounds.2)
  have rootSmooth : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => √arg.2) (label, radial) := contDiffAt_snd.sqrt bounds.1.ne'
  have angle := (Real.contDiffAt_arcsin (n := ∞) (by linarith : √radial ≠ -1) rootLt.ne).comp (label, radial) rootSmooth
  have sineNe : Real.sin (Real.arcsin (√radial)) ≠ 0 := by
    rw [Real.sin_arcsin (by linarith) rootLt.le]
    exact rootPos.ne'
  have sectionSmooth := roundSection_smooth data tube rows regular _ _ sineNe (Ioo_subset_Icc_self inside)
  exact (((contDiffAt_piLp 2).mp sectionSmooth 2).comp (label, radial) (angle.prodMk contDiffAt_fst)).pow 2

theorem trace_pairing_smooth_rows (dim : ℕ) {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    (height : Field ℝ) {site : Plane} (inside : site ∈ strip)
    (modelSmooth : ContDiffAt ℝ ∞ (uncurry (model param (roundSection data rows) height)) site) (velocity : Vec 4) :
    let sectionMap := roundSection data rows
    let beta := sectionBeta sectionMap site.1 site.2
    let physical := physicalAngularGraph param sectionMap height
    let logGraph := model param sectionMap height
    ⟪velocity, compactNormal logGraph site.1 site.2⟫_ℝ * (physicalGeometry dim logGraph site.1 site.2).trace =
      ⟪velocity, compactNormal physical beta site.2⟫_ℝ * (physicalGeometry dim physical beta site.2).trace := by
  let sectionMap := roundSection data rows
  let physical := physicalAngularGraph param sectionMap height
  let logGraph := model param sectionMap height
  let pull := fun loc : Plane => (sectionBeta sectionMap loc.1 loc.2,loc.2)
  let push := FoldedEndpointGraphChart.coordinates sectionMap
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have recover : push ∘ pull =ᶠ[𝓝 site] id := by
    filter_upwards [hood] with loc hx
    obtain ⟨_,pos,square⟩ := FoldedSquareInverse.sectionBeta_facts buffer loc.1 (valid_label hx)
    exact Prod.ext (log_of_level pos square) rfl
  have agree : uncurry logGraph =ᶠ[𝓝 site] uncurry physical ∘ pull := by
    filter_upwards [hood] with loc hx
    change model param (roundSection data rows) height loc.1 loc.2 = physicalAngularGraph param (roundSection data rows) height (sectionBeta (roundSection data rows) loc.1 loc.2) loc.2
    exact (model_eq_sample (data := data) (rows := rows) (label := loc.2) hp tube buffer height loc.1 (valid_label (site := loc) hx)).2
  have hb := (FoldedSquareInverse.sectionBeta_facts buffer site.1 (valid_label inside)).1
  have localPull : ContDiffAt ℝ 2 pull site :=
    ((inverse_smooth_rows data tube rows regular buffer site.1 site.2 inside.2).prodMk contDiffAt_snd).of_le (by simp)
  have localPush : ContDiffAt ℝ ∞ push (pull site) :=
    (FoldedEndpointGraphChart.chart_smooth hp tube regular buffer (site := pull site) hb (valid_label inside) 0).1
  have sourceHood : (Ioo (0:ℝ) (π/2) ×ˢ Ioo (0:ℝ) (π/6)) ∈ 𝓝 (pull site) := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hb,inside.2⟩
  have sourceEq : uncurry physical =ᶠ[𝓝 (pull site)] uncurry logGraph ∘ push := by
    filter_upwards [sourceHood] with loc hx
    exact sample_eq hp tube buffer height hx.1 (valid_label (show loc ∈ strip from ⟨trivial,hx.2⟩))
  have atBase : push (pull site) = site := recover.self_of_nhds
  have physicalSmooth : ContDiffAt ℝ 2 (uncurry physical) (pull site) :=
    (((atBase.symm ▸ modelSmooth).comp (pull site) localPush).congr_of_eventuallyEq sourceEq).of_le (by simp)
  exact MeridianTraceSpeedChange.field_change dim agree localPull physicalSmooth (localPush.differentiableAt (by simp)) recover velocity

theorem euler_smooth_rows (moving : MovingData) (dim : ℕ) (large : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (rows : BandRows) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (height : Field ℝ) (smooth : ChamberSmooth height)
    (time label : ℝ) (inside : label ∈ Ioo 0 (π / 6)) (small : |height time label| ≤ 1 / 2 ^ 23) :
    let sectionMap := roundSection moving rows
    contactTrace (sectionSlice sectionMap) (parameter dim) height time label =
      signedSpeedDensity (parameter dim) sectionMap height time label * graphTrace dim sectionMap height time label := by
  dsimp only
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let site : Plane := (time,label)
  let sampleMap := tubeMap param sectionMap
  let mer := FoldedLogMeridianModel.model param sectionMap height
  let density := meridianArea dim
  let scale := (√param) ^ 5
  let angle := uncurry height site
  let gradX := derivAxis 0 height time label
  let gradZ := derivAxis 1 height time label
  let scalarLag := lag param sectionMap
  let area := scalarLag site angle gradX gradZ
  let reference := timeWeight param time / timeRate param time * cos (3*label) * (measureSlice (sectionSlice sectionMap) param time label).jac
  let geom := physicalGeometry dim mer time label
  let velocity := vertical sampleMap height site
  let unitNormal := compactNormal mer time label
  have hd : 1 < dim := by omega
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hd))
  have scaleNe : scale ≠ 0 := pow_ne_zero 5 (sqrt_pos.mpr hp).ne'
  have member : site ∈ strip := ⟨trivial,inside⟩
  have near := (isOpen_univ.prod isOpen_Ioo).mem_nhds member
  have hs := smooth.contDiffAt near
  have ht := tube_regular hp tube regular buffer member angle
  have ⟨hm,sphere,rank,axial,gaps⟩ := FoldedEulerLocalModel.regularity hp tube regular buffer smooth member small
  have merDif : DifferentiableAt ℝ (uncurry mer) site := hm.differentiableAt (by simp)
  have rankAt : LinearIndependent ℝ (fun index => derivAxis index mer site.1 site.2) := by
    have atSite : LinearIndependent ℝ (fun index => tangent (uncurry mer) index site) := rank.self_of_nhds
    simpa only [tangent, PhysicalChamberJets.axis_eq_fderiv merDif] using atSite
  have densitySmooth : ContDiffAt ℝ 2 density (jet (graph sampleMap height) site) :=
    (area_regular (data := jet (uncurry mer) site) dim (blade_nonzero (physical := mer) (site := site) (hm.of_le (by simp)) rankAt)).of_le (by simp)
  have first := numerator_graph (site := site) (tube := sampleMap) (height := height) (density := density)
    (ht.of_le (by simp)) (hs.of_le (by simp)) densitySmooth
  have same : ∀ᶠ loc in 𝓝 site, ∀ value radial angular,
      graphLag density sampleMap loc value radial angular = scale * scalarLag loc value radial angular :=
    eventually_of_mem near (fun loc valid => lag_eq (dim := dim) (site := loc) hd tube regular buffer valid)
  have scaled := numerator_scale_germ height scale same
  have unitTube : ∀ᶠ arg in 𝓝 (graphSite height site), ‖sampleMap arg‖ = 1 := by
    have proj : ContinuousAt (Prod.fst : Tube → Plane) (graphSite height site) := continuousAt_fst
    filter_upwards [proj.tendsto.eventually (show ∀ᶠ loc in 𝓝 site, loc ∈ strip from near)] with arg valid
    exact tube_unit hp tube regular buffer valid arg.2
  have perp : ⟪velocity, uncurry mer site⟫_ℝ = 0 :=
    MeridianSphericalEulerSpeed.unit_derivative (field := sampleMap) (site := graphSite height site) (ht.differentiableAt (by simp)) unitTube (0,1)
  have physical := MeridianSphericalEulerSpeed.residual_speed (physical := mer) (site := site) (velocity := velocity) dim hm sphere rank axial gaps perp
  change residual density (graph sampleMap height) site velocity = -geom.density * ⟪velocity,unitNormal⟫_ℝ * geom.trace at physical
  have jets := jet_graph (tube := sampleMap) (height := height) (site := site) (ht.differentiableAt (by simp)) (hs.differentiableAt (by simp))
  have mass := area_jet (physical := mer) (site := site) dim merDif
  change density (jet (graph sampleMap height) site) = geom.density at mass
  change jet (graph sampleMap height) site = liftJet sampleMap site angle gradX gradZ at jets
  have massEq : geom.density = scale * area := by
    rw [← mass, jets]; exact same.self_of_nhds angle gradX gradZ
  have eqn : scale * numerator scalarLag height site = scale * (area * (⟪velocity, unitNormal⟫_ℝ * geom.trace)) := by
    rw [← scaled, first]
    change -residual density (graph sampleMap height) site velocity = _
    rw [physical, massEq]; ring
  have numeratorEq := mul_left_cancel₀ scaleNe eqn
  have transfer := trace_pairing_smooth_rows dim hp tube regular buffer height member hm velocity
  let beta := sectionBeta sectionMap time label
  let physicalNormal := compactNormal (physicalAngularGraph param sectionMap height) beta label
  change ⟪velocity, unitNormal⟫_ℝ * geom.trace = ⟪velocity, physicalNormal⟫_ℝ * graphTrace dim sectionMap height time label at transfer
  rw [transfer] at numeratorEq
  have speedEq := vertical_sample hp tube regular buffer member height
  change velocity = _ at speedEq
  change numerator scalarLag height site / reference = area / reference * ⟪deriv (FoldedAngularSpliceAssembly.sample param sectionMap time label) angle,physicalNormal⟫_ℝ * graphTrace dim sectionMap height time label
  rw [numeratorEq, speedEq]
  ring

end Cartan.FoldedSmoothRowContactEuler
