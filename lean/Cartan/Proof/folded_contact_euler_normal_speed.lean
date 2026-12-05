import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Lib.FoldedEulerGraphLagrangian
import Cartan.Lib.FoldedEulerLocalModel

noncomputable section

open Function Filter Set Real
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation FoldedContactNormalVariation FoldedGraphWindowCalibration
open PlaneParametricEulerEquation MeridianHeightJetEuler FoldedEulerGraphLagrangian PhysicalMeridianEulerEquation

set_option maxHeartbeats 1400000

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

theorem folded_contact_euler_normal_speed : Cartan.Spec.folded_contact_euler_normal_speed := by
  intro moving dim large
  dsimp only
  intro tube rows cap buffer height smooth time label inside small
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
  have regular (band) := (cap band).1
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
  have transfer := FoldedEulerLocalModel.trace_transfer dim hp tube cap buffer height member hm velocity
  let beta := sectionBeta sectionMap time label
  let physicalNormal := compactNormal (physicalAngularGraph param sectionMap height) beta label
  change ⟪velocity, unitNormal⟫_ℝ * geom.trace = ⟪velocity, physicalNormal⟫_ℝ * graphTrace dim sectionMap height time label at transfer
  rw [transfer] at numeratorEq
  have speedEq := vertical_sample hp tube regular buffer member height
  change velocity = _ at speedEq
  change numerator scalarLag height site / reference = area / reference * ⟪deriv (FoldedAngularSpliceAssembly.sample param sectionMap time label) angle,physicalNormal⟫_ℝ * graphTrace dim sectionMap height time label
  rw [numeratorEq, speedEq]
  ring

end Cartan.Proof
