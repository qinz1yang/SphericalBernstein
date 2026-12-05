import Cartan.Lib.AxialFocalCollarGerms
import Cartan.Lib.AxialFocalSignedTubeChart

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Matrix.Norms.Frobenius

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

namespace Cartan.AxialFocalClosedGraphSamples

open AxialFocalWeightedEuler AxialFocalCollarGerms AxialFocalSignedTubeChart
open Folded SharpContinuation FoldedCenterPreparation FoldedAxialBarrierContact FoldedTraceMotion
open FoldedEndpointOrbitTangents
open AxialFocalSignedTubeChart renaming tubeChart → signedChart

attribute [local irreducible] AxialFocalSignedTubeChart.tubeChart FoldedTestPackedPath.meridian

variable {data : MovingData} {rows : BandRows} {param : ℝ}

theorem site_label {site : Plane} (member : site ∈ sites) :
    wall - (AxialFocalWeightedEuler.coordinates site).2 ∈ labels := by
  simpa [AxialFocalWeightedEuler.coordinates] using label_valid member.2

theorem closed_transfer (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {field : Plane → ℝ} (cont : ∀ point ∈ window, ContinuousAt field point)
    (even : ∀ point : Plane, field (|point.1|, |point.2|) = field point)
    {carrier : Set (Vec 4)} (closed : IsClosed carrier)
    (axial : MapsTo Mirror.axial.linear carrier carrier) (focal : MapsTo Mirror.wall.linear carrier carrier)
    (regular : ∀ point ∈ quadrant, signedChart data rows param (point, field point) ∈ carrier)
    {point : Plane} (inside : point ∈ window) : signedChart data rows param (point, field point) ∈ carrier := by
  let site := fold point
  let base := AxialFocalWeightedEuler.coordinates site
  have member : site ∈ sites := fold_sites inside
  have baseEq : base = (|point.1|, |point.2|) := by simp [base, site, fold, AxialFocalWeightedEuler.coordinates]
  have fieldEq : field base = field point := baseEq ▸ even point
  have chartC := (chart_smooth positive tube cap buffer (base,field base) (site_label member)).continuousAt
  have chartLimit := (chartC.comp (f := fun pos => (pos,field pos))
    (continuousAt_id.prodMk (cont base (coordinates_window member)))).tendsto.comp (approach site)
  have atBase : signedChart data rows param (base,field base) ∈ carrier :=
    closed.mem_of_tendsto chartLimit ((inward_quadrant member).mono fun _ hs => regular _ hs)
  apply transfer positive tube cap buffer (· ∈ carrier) (fun _ hx => axial hx) (fun _ hx => focal hx)
  simpa only [← baseEq, ← fieldEq] using atBase

theorem norm_near_site (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (member : site ∈ sites) (amount : ℝ) :
    ∀ᶠ point in 𝓝 (AxialFocalWeightedEuler.coordinates site, amount), ‖signedChart data rows param point‖ = 1 := by
  have near : ∀ᶠ point : Input in 𝓝 (AxialFocalWeightedEuler.coordinates site, amount), point.1 ∈ window :=
    continuousAt_fst (window_open.mem_nhds (coordinates_window member))
  filter_upwards [near] with point hp
  let field := fun _ : Plane => point.2
  let carrier : Set (Vec 4) := {vec | ‖vec‖ = 1}
  apply closed_transfer positive tube cap buffer (field := field) (carrier := carrier)
    (fun _ _ => continuousAt_const) (fun _ => rfl) (isClosed_eq continuous_norm continuous_const)
    (fun vec hv => (Mirror.axial.norm vec).trans hv) (fun vec hv => (Mirror.wall.norm vec).trans hv) _ hp
  intro pos hpos
  change ‖signedChart data rows param (pos,(fun _ _ : ℝ => point.2) (Real.log pos.1) (wall - pos.2))‖ = 1
  rw [positive_sample data rows param (fun _ _ => point.2) hpos.1.1]
  exact FoldedTestPackedPath.meridian_unit positive tube cap buffer _ _
    (label_valid ⟨(logSite_inside hpos).1, (logSite_inside hpos).2.le⟩)

theorem principal_graph {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution dim (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ quadrant) :
    let sample := signedChart data rows (parameter dim) (point, reflected value point)
    ContainsOrbit (Round.inSpace (range map)) sample ∧ 0 < sample 2 ∧ ∀ idx, 0 < gap sample.ofLp idx := by
  have hl := logSite_inside inside
  have valid := label_valid ⟨hl.1, hl.2.le⟩
  have small : |uncurry height (logSite point)| ≤ 1 / 2 ^ 18 := (gate.1 _ _ valid).trans (by norm_num)
  dsimp only
  rw [field_agrees extend inside]
  have sampleEq : signedChart data rows (parameter dim) (point,uncurry height (logSite point)) =
      FoldedTestPackedPath.meridian data rows (parameter dim) height (logSite point) :=
    positive_sample data rows _ height inside.1.1
  rw [sampleEq]
  exact ⟨FoldedFocalMeridianCoordinates.contains positive tube cap buffer solution (logSite point) valid,
    (FoldedTestPackedPath.meridian_axis positive height (logSite point)).1,
    fun idx => (FoldedTestPackedPath.meridian_gaps positive buffer height (logSite point) valid small idx).2 (.inl hl)⟩

private theorem closed_orbits {dim : ℕ} {surface : Set (Vec (dim+6))} (closed : IsClosed surface) :
    IsClosed {vec | ContainsOrbit surface vec} := by
  let axes := {vector : Vec dim // ‖vector‖ = 1}
  let rotated := fun (vector : axes) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) =>
    (Polar.actLinearIsometry rotation 1) ∘ (PhysicalGraphPlacement.meridian vector.val vector.property)
  have eqn : {vec | ContainsOrbit surface vec} = ⋂ vector : axes, ⋂ rotation, rotated vector rotation ⁻¹' surface := by
    ext vec
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact ⟨fun hit vector rotation => hit vector.val vector.property rotation,
      fun hit vector unit rotation => hit ⟨vector,unit⟩ rotation⟩
  rw [eqn]
  exact isClosed_iInter fun vector => isClosed_iInter fun rotation => closed.preimage
    ((Polar.actLinearIsometry rotation 1).continuous.comp (PhysicalGraphPlacement.meridian vector.val vector.property).continuous)

private theorem axial_moves_orbit {dim : ℕ} {surface : Set (Vec (dim+6))} {vec : Vec 4}
    (onOrbit : ContainsOrbit surface vec) : ContainsOrbit surface (Mirror.axial.linear vec) := by
  intro vector unit rotation
  have identity : meridianPoint vector (Mirror.axial.linear vec) = meridianPoint (-vector) vec := by
    change (Cartan.coordinates dim).symm (WithLp.toLp 2 ((-vec 2) • vector, _)) =
      (Cartan.coordinates dim).symm (WithLp.toLp 2 (vec 2 • -vector, _))
    rw [neg_smul, smul_neg]; rfl
  rw [identity]
  exact onOrbit (-vector) ((norm_neg _).trans unit) rotation

private theorem wall_moves_orbit {dim : ℕ} {surface : Set (Vec (dim+6))} {vec : Vec 4}
    (onOrbit : ContainsOrbit surface vec) : ContainsOrbit surface (Mirror.wall.linear vec) := by
  intro vector unit rotation
  obtain ⟨other, eqn⟩ := FoldedFocalMeridianCoordinates.mirror_meridian vector vec
  rw [eqn, Polar.act_act, one_mul]
  exact onOrbit vector unit (rotation * other)

theorem graph_orbits {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution dim (roundSection data rows) force time map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {value : Plane → ℝ} (extend : ExtendsHeight height value)
    {point : Plane} (inside : point ∈ window) : ContainsOrbit (Round.inSpace (range map))
      (signedChart data rows (parameter dim) (point, reflected value point)) := by
  have closed : IsClosed (Round.inSpace (range map)) :=
    ((isCompact_range solution.embedding.isEmbedding.continuous).image continuous_subtype_val).isClosed
  apply closed_transfer positive tube cap buffer (carrier := {vec | ContainsOrbit (Round.inSpace (range map)) vec})
    (fun _ hp => field_cont extend hp) (fun pos => by simp [reflected, fold]) (closed_orbits closed)
    (fun _ => axial_moves_orbit) (fun _ => wall_moves_orbit) _ inside
  exact fun _ hp => (principal_graph positive tube cap buffer solution gate extend hp).1

end Cartan.AxialFocalClosedGraphSamples
