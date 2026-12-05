import Cartan.Lib.FoldedOuterMeridianRoots
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.FoldedReflectionBinding

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

set_option maxHeartbeats 1200000

namespace Cartan.FoldedOuterRayOrbits

open AngularCylinder Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas FoldedOuterMeridianRoots
  FoldedSharpLevelCoordinates Cylinder

variable {dim : ℕ} {param : ℝ} {moving : MovingData} {rows : BandRows} {ray : RayMap}

attribute [local irreducible] roundSection sectionSlice parallelSlice meridianPoint

def orbitPoint (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation) (param : ℝ) (ray : RayMap)
    (rad label amount : ℝ) := location (stripTime param rad) (ray (stripTime param rad, sourceDirection rotation label, amount)) axis

theorem sample_eq (axis : Vec dim) (param : ℝ) (ray : RayMap) (rad label amount : ℝ) :
    sample axis param ray ((rad, label), amount) = orbitPoint axis 1 param ray rad label amount := by
  simp only [sample, FoldedLiftedGraphSamples.placement, site, direction, FoldedDoubledRaySamples.source_unit, inv_one, one_smul,
    orbitPoint]

theorem positive_sample (positive : 0 < param) {sectionMap : Field (Vec 4)} (forward : Forward param sectionMap ray)
    (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation) (logq label amount : ℝ) (valid : label ∈ labels)
    (band : |amount| < 1/2^22) : orbitPoint axis rotation param ray (Real.exp logq) label amount =
      location (stripTime param (Real.exp logq)) (orbitRay sectionMap rotation logq label amount) axis := by
  rw [orbitPoint, forward.regular logq label valid rotation _
    (abs_of_pos (BindingLevelPhysicalSamples.strip_positive positive logq)) amount band]

theorem act_mem_iff {surface : Set (Sphere (dim + 5))} (invar : invariant surface)
    (rotation : FoldedBindingDisk.Rotation) (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) (target : Vec (dim+6)) :
    act rotation orthogonal target ∈ Round.inSpace surface ↔ target ∈ Round.inSpace surface := by
  have maps (rot : FoldedBindingDisk.Rotation) (orth : Matrix.orthogonalGroup (Fin dim) ℝ) :
      MapsTo (act rot orth) (Round.inSpace surface) (Round.inSpace surface) :=
    mapsTo_iff_image_subset.mpr (invar rot orth).le
  refine ⟨fun hit => ?_, fun mem => maps rotation orthogonal mem⟩
  simpa only [Polar.act_act, inv_mul_cancel, FoldedOrbitSymmetries.act_identity] using maps rotation⁻¹ orthogonal⁻¹ hit

def inserted (time : ℝ) (vec : Vec 3) : Vec 4 := !₂[warp time * vec 0, warp time * vec 1,
  Real.tanh time, warp time * vec 2]

theorem orbit_meridian (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation)
    (rad label amount : ℝ) (valid : label ∈ labels) (band : |amount| < 1/2^22) :
    let time := stripTime param rad
    let angular := FoldedDoubledRaySamples.sample moving rows param time (label, amount)
    orbitPoint axis rotation param ray rad label amount = act rotation 1 (meridianPoint axis (inserted time angular)) := by
  dsimp only
  rw [orbitPoint, FoldedDoubledRaySamples.forward_sample positive tube cap buffer forward _ valid band]
  exact BindingLevelPhysicalSamples.location_sample ..

theorem orbit_mem_iff (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) {surface : Set (Sphere (dim + 5))} (invar : invariant surface)
    {fixed axis : Vec dim} (same : ‖fixed‖ = ‖axis‖) (rotation : FoldedBindingDisk.Rotation)
    (rad label amount : ℝ) (valid : label ∈ labels) (band : |amount| < 1/2^22) :
    orbitPoint axis rotation param ray rad label amount ∈ Round.inSpace surface ↔
      sample fixed param ray ((rad, label), amount) ∈ Round.inSpace surface := by
  obtain ⟨orth, moves⟩ := Polar.exists_axial_orthogonal fixed axis same
  rw [sample_eq, orbit_meridian positive tube cap buffer forward _ _ _ _ _ valid band,
    orbit_meridian positive tube cap buffer forward fixed 1 _ _ _ valid band, FoldedOrbitSymmetries.act_identity,
    ← moves, ← FoldedOrbitSymmetries.act_meridian]
  exact act_mem_iff invar rotation orth _

theorem reflected_sample (positive : 0 < param) (forward : Forward param (roundSection moving rows) ray)
    {surface : Set (Sphere (dim + 5))} (invar : invariant surface) (reflect : sigma '' surface = surface)
    (axis : Vec dim) (logq label amount : ℝ) (valid : label ∈ labels) (band : |amount| < 1/2^22)
    (inside : sample axis param ray ((Real.exp logq, label), amount) ∈ Round.inSpace surface) :
    sample axis param ray ((Real.exp logq, -label), -amount) ∈ Round.inSpace surface := by
  let time := stripTime param (Real.exp logq)
  let physical := roundSection moving rows
  let angular := parallelSlice (sectionSlice physical) logq label amount
  have negValid : -label ∈ labels := ⟨by linarith [valid.2], by linarith [valid.1]⟩
  have rep (other amp : ℝ) (member : other ∈ labels) (small : |amp| < 1/2^22) :
      sample axis param ray ((Real.exp logq, other), amp) =
      meridianPoint axis (inserted time (parallelSlice (sectionSlice physical) logq other amp)) := by
    rw [sample_eq, positive_sample positive forward axis 1 _ _ _ member small]
    exact (BindingLevelPhysicalSamples.location_sample axis 1 time (parallelSlice (sectionSlice physical) logq other amp)).trans
      (FoldedOrbitSymmetries.act_identity _)
  rw [rep label amount valid band] at inside
  rw [rep _ _ negValid (by simpa using band), FoldedEndpointSignedGraph.parallel_reflect]
  have mirror : inserted time (FoldedOrbitGapReflection.mirror angular) = FoldedLabelReflection.mirror (inserted time angular) := by
    rw [show FoldedOrbitGapReflection.mirror angular = !₂[angular 0, -angular 1, -angular 2] from rfl]
    ext index
    fin_cases index <;> simp [inserted, FoldedLabelReflection.mirror]
  change meridianPoint axis (inserted time (FoldedOrbitGapReflection.mirror angular)) ∈ _
  rw [mirror]
  obtain ⟨rot, eqn⟩ := FoldedReflectionBinding.reflected_meridian axis (inserted time angular)
  obtain ⟨point, member, placed⟩ := inside
  have hit : reflection dim point.val ∈ Round.inSpace surface := ⟨sigma point, reflect ▸ mem_image_of_mem sigma member, rfl⟩
  change point.val = meridianPoint axis (inserted time angular) at placed
  rw [placed, eqn] at hit
  exact (act_mem_iff invar rot 1 _).mp hit

theorem continuous_rad (axis : Vec dim) (rotation : FoldedBindingDisk.Rotation) (positive : 0 < param)
    {sectionMap : Field (Vec 4)} (forward : Forward param sectionMap ray) (label : ℝ)
    {profile : ℝ → ℝ} {rad : ℝ} (hc : ContinuousAt profile rad) :
    ContinuousAt (fun value => orbitPoint axis rotation param ray value label (profile value)) rad := by
  have clock : Continuous (stripTime param) := by
    change Continuous (fun value => stripTime param value)
    simp only [stripTime, ite_eq_right positive.ne']
    exact Real.continuous_arsinh.comp (continuous_id.div_const (√param))
  have dirNe := FoldedDoubledRaySamples.source_ne_zero rotation label
  have reg := (forward.smooth.contDiffAt ((isOpen_ne_fun continuous_snd.fst continuous_const).mem_nhds
    (show (stripTime param rad, sourceDirection rotation label, profile rad) ∈ _ from dirNe))).continuousAt
  have path := reg.comp (x := rad) (f := fun value => (stripTime param value, sourceDirection rotation label, profile value))
    (clock.continuousAt.prodMk (continuousAt_const.prodMk hc))
  have axial : Continuous (fun value => Real.tanh (stripTime param value)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp clock).div (Real.continuous_cosh.comp clock) (fun _ => (Real.cosh_pos _).ne')
  have hc' := (joinCLM dim 6).continuous.continuousAt.comp (f := fun value =>
    (Real.tanh (stripTime param value) • axis, warp (stripTime param value) • ray (stripTime param value, sourceDirection rotation label, profile value)))
    (x := rad) ((axial.continuousAt.smul continuousAt_const).prodMk
      (((Real.continuous_cosh.comp clock).continuousAt.inv₀ (Real.cosh_pos _).ne').smul path))
  exact hc'.congr (.of_forall fun value => joinCLM_apply (Real.tanh (stripTime param value) • axis)
    (warp (stripTime param value) • ray (stripTime param value, sourceDirection rotation label, profile value)))

end Cartan.FoldedOuterRayOrbits
