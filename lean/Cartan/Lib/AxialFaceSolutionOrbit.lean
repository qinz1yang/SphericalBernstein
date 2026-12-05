import Cartan.Lib.AxialFaceHeightDerivatives
import Cartan.Lib.AxialFaceSignedTube

noncomputable section

open Filter Set Function Topology
open scoped ContDiff

set_option maxHeartbeats 1300000
set_option maxRecDepth 4400

namespace Cartan.AxialFaceSolutionOrbit

open AxialFocalWeightedEuler AxialFaceHeightDerivatives Folded FoldedCenterPreparation SharpContinuation
open FoldedAxialBarrierContact FoldedTraceMotion FoldedEndpointOrbitTangents
open FoldedTestPackedPath hiding sites
open AxialFaceSignedTube
open AxialFocalWeightedEuler renaming coordinates → faceCoordinates
open AxialFaceSignedTube renaming chart → signedTube

variable {data : MovingData} {param : ℝ} {rows : BandRows}

theorem site_label {site : Plane} (inside : site ∈ sites) : site.2 ∈ labels :=
  ⟨by linarith [Real.pi_pos,inside.2.1],inside.2.2⟩

theorem site_input {site : Plane} (inside : site ∈ sites) : wall - (faceCoordinates site).2 ∈ labels := by
  simpa only [AxialFocalWeightedEuler.coordinates,sub_sub_cancel] using site_label inside

theorem quadrant_label {point : Plane} (inside : point ∈ quadrant) : (logSite point).2 ∈ Ioo 0 wall :=
  ⟨sub_pos.mpr inside.2.2,sub_lt_self _ inside.2.1⟩

theorem log_sample (height : Field ℝ) {point : Plane} (hp : 0 < point.1) :
    signedTube data rows param (point,uncurry height (logSite point)) = meridian data rows param height (logSite point) := by
  simp only [AxialFaceSignedTube.chart,toParameters,meridian,input,logSite,comp_apply,time_parameter hp]

attribute [local irreducible] AxialFaceSignedTube.chart FoldedTestPackedPath.meridian meridianPoint roundSection

theorem principal {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {force time map height} (solution : Solution dim (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ quadrant) :
    let sample := signedTube data rows (parameter dim) (point,reflected value point)
    ContainsOrbit (Round.inSpace (range map)) sample ∧ 0 < sample 2 ∧ ∀ index, 0 < gap sample.ofLp index := by
  dsimp only
  rw [reflect_eq extend inside, log_sample height inside.1.1]
  have hl := quadrant_label inside
  have valid : (logSite point).2 ∈ labels := ⟨by linarith [Real.pi_pos,hl.1],hl.2.le⟩
  have size := (gate.1 (logSite point).1 _ valid).trans (by norm_num : (1:ℝ)/2^23 ≤ 1/2^18)
  exact ⟨FoldedFocalMeridianCoordinates.contains positive tube cap buffer solution _ valid,
    (meridian_axis positive height _).1,fun index => (meridian_gaps positive buffer height _ valid size index).2 (.inl hl)⟩

theorem height_bound {height : Field ℝ} {sectionMap : Field (Vec 4)} (gate : ClosedJet param sectionMap height)
    {value : Plane → ℝ} (extend : ExtendsHeight height value) {site : Plane} (inside : site ∈ sites) :
    |reflected value (faceCoordinates site)| ≤ 1/2^23 := by
  letI : positiveSteps.NeBot := inferInstanceAs (𝓝[>] (0:ℝ)).NeBot
  apply le_of_tendsto (((reflected_continuous extend inside).tendsto.comp (step_limit site)).abs)
  filter_upwards [step_quadrant inside] with step hp
  rw [Function.comp_apply,reflect_eq extend hp]
  have hl := quadrant_label hp
  exact gate.1 _ _ ⟨by linarith [Real.pi_pos,hl.1],hl.2.le⟩

private theorem reflect_property (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (property : Vec 4 → Prop) (axial : ∀ sample, property sample → property (Mirror.axial.linear sample))
    (focal : ∀ sample, property sample → property (Mirror.wall.linear sample)) (point : Plane) (amount : ℝ)
    (core : property (signedTube data rows param ((|point.1|,|point.2|),amount))) :
    property (signedTube data rows param (point,amount)) := by
  have rad : property (signedTube data rows param ((point.1,|point.2|),amount)) := by
    rcases le_total 0 point.1 with pos | neg
    · simpa [abs_of_nonneg pos] using core
    · rw [abs_of_nonpos neg] at core
      simpa only [← axial_reflect positive tube cap buffer, neg_neg] using axial _ core
  rcases le_total 0 point.2 with pos | neg
  · simpa only [abs_of_nonneg pos,Prod.mk.eta] using rad
  · rw [abs_of_nonpos neg] at rad
    simpa only [← focal_reflect positive tube cap buffer, neg_neg, Prod.mk.eta] using focal _ rad

private theorem fold_params (point : Plane) : faceCoordinates (fold point) = (|point.1|,|point.2|) := by
  simp only [AxialFocalWeightedEuler.coordinates,fold,sub_sub_cancel]

theorem unit_near (positive : 0 < param) (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {site : Plane} (inside : site ∈ sites) (height : ℝ) :
    ∀ᶠ arg in 𝓝 (faceCoordinates site,height), ‖signedTube data rows param arg‖ = 1 := by
  have atSite {other : Plane} (valid : other ∈ sites) (amount : ℝ) :
      ‖signedTube data rows param (faceCoordinates other,amount)‖ = 1 := by
    have smooth := AxialFaceSignedTube.smooth positive tube cap buffer (faceCoordinates other,amount) (site_input valid)
    have approach := (step_limit other).prodMk_nhds (tendsto_const_nhds (x := amount))
    letI : positiveSteps.NeBot := inferInstanceAs (𝓝[>] (0:ℝ)).NeBot
    apply tendsto_nhds_unique (smooth.continuousAt.norm.tendsto.comp approach)
    apply tendsto_const_nhds.congr'
    filter_upwards [step_quadrant valid] with step hp
    let point := inward other step
    change 1 = ‖signedTube data rows param (point,amount)‖
    have eqn : signedTube data rows param (point,amount) = meridian data rows param (fun _ _ => amount) (logSite point) :=
      log_sample (point := point) (fun _ _ => amount) hp.1.1
    rw [eqn]
    have hl := quadrant_label hp
    exact (meridian_unit positive tube cap buffer _ _ ⟨by linarith [hl.1, Real.pi_pos],hl.2.le⟩).symm
  filter_upwards [(continuous_fst.continuousAt (x := (faceCoordinates site,height))).tendsto.eventually (fold_near inside)] with arg hh
  apply reflect_property positive tube cap buffer (fun sample => ‖sample‖ = 1) (fun v hv => (Mirror.axial.norm v).trans hv)
    (fun v hv => (Mirror.wall.norm v).trans hv)
  exact fold_params arg.1 ▸ atSite hh arg.2

private theorem axial_orbit {dim : ℕ} {surface : Set (Vec (dim+6))} {sample : Vec 4} (h : ContainsOrbit surface sample) :
    ContainsOrbit surface (Mirror.axial.linear sample) := by
  intro axis unit rotation
  have eqn : meridianPoint axis (Mirror.axial.linear sample) = meridianPoint (-axis) sample := by
    apply (FoldedBindingAmbient.targetCoords dim).injective
    rw [meridian_blocks, meridian_blocks]
    apply Prod.ext
    · change -sample 2 • axis = sample 2 • -axis
      rw [neg_smul,smul_neg]
    · rfl
  rw [eqn]; exact h _ (by simpa using unit) rotation

private theorem focal_orbit {dim : ℕ} {surface : Set (Vec (dim+6))} {sample : Vec 4} (h : ContainsOrbit surface sample) :
    ContainsOrbit surface (Mirror.wall.linear sample) := by
  intro axis unit rotation
  obtain ⟨motion,agree⟩ := FoldedFocalMeridianCoordinates.mirror_meridian axis sample
  rw [agree, Polar.act_act, one_mul]
  exact h axis unit _

theorem graph_near {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {force time map height} (solution : Solution dim (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {site : Plane} (inside : site ∈ sites) : ∀ᶠ point in 𝓝 (faceCoordinates site),
    ContainsOrbit (Round.inSpace (range map)) (signedTube data rows (parameter dim) (point,reflected value point)) := by
  have closed : IsClosed (Round.inSpace (range map)) :=
    ((isCompact_range solution.embedding.isEmbedding.continuous).image continuous_subtype_val).isClosed
  have atSite {other : Plane} (valid : other ∈ sites) : ContainsOrbit (Round.inSpace (range map))
      (signedTube data rows (parameter dim) (faceCoordinates other,value other)) := by
    let origin := faceCoordinates other
    have back : reflected value origin = value other := congrArg value (fold_base valid)
    have chartC := (AxialFaceSignedTube.smooth positive tube cap buffer (origin,reflected value origin) (site_input valid)).continuousAt
    have limit := chartC.tendsto.comp ((step_limit other).prodMk_nhds ((reflected_continuous extend valid).tendsto.comp (step_limit other)))
    intro axis unit rotation
    let place := PhysicalGraphPlacement.place rotation axis unit
    have placed := place.continuous.continuousAt.tendsto.comp limit
    letI : positiveSteps.NeBot := inferInstanceAs (𝓝[>] (0:ℝ)).NeBot
    rw [← back]
    change place (signedTube data rows (parameter dim) (origin,reflected value origin)) ∈ _
    apply closed.mem_of_tendsto placed
    filter_upwards [step_quadrant valid] with step hp
    exact (principal positive tube cap buffer solution gate extend hp).1 axis unit rotation
  filter_upwards [fold_near inside] with point hp
  apply reflect_property positive tube cap buffer (ContainsOrbit (Round.inSpace (range map)))
    (fun _ h => axial_orbit h) (fun _ h => focal_orbit h)
  exact fold_params point ▸ atSite hp

end Cartan.AxialFaceSolutionOrbit
