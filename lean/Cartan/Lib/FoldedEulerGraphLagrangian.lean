import Cartan.Lib.MeridianHeightJetEuler
import Cartan.Lib.FoldedGraphWindowCalibration
import Cartan.Lib.PhysicalMeridianEulerEquation
import Cartan.Lib.FoldedContactNormalVariation

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedEulerGraphLagrangian

set_option maxHeartbeats 1200000

open Folded FoldedCenterPreparation SharpContinuation FoldedLogMeridianModel FoldedLogMeridianWeights
open FoldedGraphWindowCalibration FoldedEndpointAngularFrame MeridianHeightJetEuler
open PlaneParametricEulerEquation PhysicalMeridianEulerEquation

attribute [local irreducible] Folded.roundSection Folded.sectionBeta Folded.sectionSlice Folded.physicalAngularGraph

def tubeMap (param : ℝ) (sectionMap : Field (Vec 4)) (arg : Tube) : Point :=
  FoldedLogMeridianModel.insert (radius param arg.1.1 • parallelSlice (sectionSlice sectionMap) arg.1.1 arg.1.2 arg.2, FoldedLogMeridianWeights.axis param arg.1.1)

def lag (param : ℝ) (sectionMap : Field (Vec 4)) : Lagrangian := fun site => contactDensity (sectionSlice sectionMap) param site.1 site.2

theorem graph_field (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ) :
    graph (tubeMap param sectionMap) height = uncurry (model param sectionMap height) := rfl

theorem tube_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (inside : site ∈ strip) (angle : ℝ) : ContDiffAt ℝ ∞ (tubeMap param (roundSection data rows)) (site,angle) := by
  let loc : Tube := (site,angle)
  have ts : ContDiff ℝ ∞ (timeRate param) := by unfold timeRate; fun_prop (disch := intros; positivity)
  have axs : ContDiff ℝ ∞ (FoldedLogMeridianWeights.axis param) := ts.inv fun time => (rate_pos hp time).ne'
  have rs : ContDiff ℝ ∞ (radius param) := (contDiff_const.mul contDiff_id.neg.exp).mul axs
  have coord : ContDiffAt ℝ ∞ (fun p : Tube => p.1.1) loc := contDiffAt_fst.fst
  have pts := (log_slice tube regular buffer site.1 (valid_label inside)).1.comp loc (f := Prod.fst) contDiffAt_fst
  have ns := (log_normal tube regular buffer site.1 (valid_label inside)).1.comp loc (f := Prod.fst) contDiffAt_fst
  exact FoldedLogMeridianModel.insert.contDiff.contDiffAt.comp loc (((rs.contDiffAt.comp loc coord).smul
    ((contDiffAt_snd.cos.smul pts).add (contDiffAt_snd.sin.smul ns))).prodMk (axs.contDiffAt.comp loc coord))

theorem tube_unit {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (inside : site ∈ strip) (angle : ℝ) : ‖tubeMap param (roundSection data rows) (site,angle)‖ = 1 := by
  change ‖uncurry (model param (roundSection data rows) (fun _ _ => angle)) site‖ = 1
  exact FoldedLogOrbitPatches.model_unit (data := data) (rows := rows) hp tube regular buffer (fun _ _ => angle) site
    ⟨trivial,valid_label (site := site) inside⟩

theorem sample_tube {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (buffer : SectionBuffer (roundSection data rows)) {site : Plane} (inside : site ∈ strip) (angle : ℝ) :
    FoldedAngularSpliceAssembly.sample param (roundSection data rows) site.1 site.2 angle = tubeMap param (roundSection data rows) (site,angle) := by
  let sectionMap := roundSection data rows
  let beta := sectionBeta sectionMap site.1 site.2
  let value := sectionMap beta site.2 2
  obtain ⟨hb,pos,square⟩ := FoldedSquareInverse.sectionBeta_facts buffer site.1 (valid_label inside)
  have entry := FoldedEndpointRadialWeights.source_entry buffer hb (valid_label inside)
  have unit := FoldedMeridianUndilation.roundSection_unit data rows (beta := beta) tube (valid_label inside)
  have ax := FoldedEndpointRadialWeights.dilated_axial hp unit entry
  have weights := weights_log hp entry
  dsimp only at weights
  rw [log_of_level pos square] at weights
  have realAxis : FoldedAngularSpliceAssembly.center param sectionMap site.1 site.2 2 = FoldedLogMeridianWeights.axis param site.1 := ax.trans weights.1.symm
  have radEq : √(1 - FoldedLogMeridianWeights.axis param site.1 ^ 2) = radius param site.1 := by
    rw [show 1 - FoldedLogMeridianWeights.axis param site.1 ^ 2 = radius param site.1 ^ 2 by linarith only [unit_weights hp site.1], Real.sqrt_sq (radius_pos hp _).le]
  dsimp only [FoldedAngularSpliceAssembly.sample]
  rw [show FoldedAngularSpliceAssembly.center param (roundSection data rows) site.1 site.2 2 = _ from realAxis, radEq]
  rfl

theorem vertical_sample {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (inside : site ∈ strip) (height : Field ℝ) :
    vertical (tubeMap param (roundSection data rows)) height site =
      deriv (FoldedAngularSpliceAssembly.sample param (roundSection data rows) site.1 site.2) (uncurry height site) := by
  rw [funext (sample_tube hp tube buffer inside)]
  exact ((tube_regular hp tube regular buffer inside _).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ site).prodMk (hasDerivAt_id _))).deriv.symm

theorem area_jet (dim : ℕ) {physical : Field Point} {site : Plane} (smooth : DifferentiableAt ℝ (uncurry physical) site) :
    meridianArea dim (jet (uncurry physical) site) = (physicalGeometry dim physical site.1 site.2).density := by
  rw [MeridianAreaBivector.physical_density, mul_comm]
  simp only [meridianArea, jet, tangent, PhysicalChamberJets.axis_eq_fderiv smooth]
  rfl

private def affine (site : Plane) (angle radial angular : ℝ) : Field ℝ := fun time label =>
  angle + radial * (time - site.1) + angular * (label - site.2)

private theorem affine_jet (site : Plane) (angle radial angular : ℝ) :
    let height := affine site angle radial angular
    uncurry height site = angle ∧ derivAxis 0 height site.1 site.2 = radial ∧ derivAxis 1 height site.1 site.2 = angular := by
  dsimp only
  constructor
  · simp [affine, uncurry]
  constructor
  · change deriv (fun time => angle + radial * (time - site.1) + angular * (site.2 - site.2)) site.1 = radial
    have hd := ((((hasDerivAt_id site.1).sub_const site.1).const_mul radial).const_add angle).add_const (angular * (site.2 - site.2))
    simpa using hd.deriv
  · change deriv (fun label => angle + radial * (site.1 - site.1) + angular * (label - site.2)) site.2 = angular
    have hd := (((hasDerivAt_id site.2).sub_const site.2).const_mul angular).const_add (angle + radial * (site.1 - site.1))
    simpa using hd.deriv

theorem lag_eq {dim : ℕ} (hd : 1 < dim) {data : MovingData} (tube : BufferedTube data (parameter dim))
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (inside : site ∈ strip) (angle radial angular : ℝ) :
    graphLag (meridianArea dim) (tubeMap (parameter dim) (roundSection data rows)) site angle radial angular =
      (√(parameter dim)) ^ 5 * lag (parameter dim) (roundSection data rows) site angle radial angular := by
  let param := parameter dim
  let sectionMap := roundSection data rows
  let height := affine site angle radial angular
  have hp : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hd))
  have hs : ContDiff ℝ ∞ (uncurry height) := by
    change ContDiff ℝ ∞ (fun loc : Plane => angle + radial * (loc.1 - site.1) + angular * (loc.2 - site.2))
    fun_prop
  have loc := tube_regular hp tube regular buffer inside (uncurry height site)
  have smoothGraph : ContDiffAt ℝ ∞ (uncurry (model param sectionMap height)) site :=
    loc.comp site (f := graphSite height) (contDiffAt_id.prodMk hs.contDiffAt)
  have left := area_jet (physical := model param sectionMap height) (site := site) dim (smoothGraph.differentiableAt (by simp))
  have eqn := jet_graph (tube := tubeMap param sectionMap) (site := site) (height := height) (loc.differentiableAt (by simp)) (hs.differentiable (by simp) site)
  change jet (uncurry (model param sectionMap height)) site = _ at eqn
  have measure := FoldedLogGraphContactGram.density_model (height := height) (site := site) (points := sectionSlice sectionMap) hd (log_slice tube regular buffer site.1 (valid_label inside)).1
    (log_normal tube regular buffer site.1 (valid_label inside)).1 hs.contDiffAt (angular_data (height := height) (site := site) tube regular buffer hs.contDiffOn inside).2
  change meridianArea dim (jet (uncurry (model param sectionMap height)) site) = _ at left
  rw [eqn] at left
  obtain ⟨atBase,dx,dz⟩ := affine_jet site angle radial angular
  change uncurry height site = _ at atBase
  change derivAxis 0 height site.1 site.2 = _ at dx
  change derivAxis 1 height site.1 site.2 = _ at dz
  dsimp only at measure
  have combined := left.trans measure
  rw [atBase, dx, dz] at combined
  exact combined

end Cartan.FoldedEulerGraphLagrangian
