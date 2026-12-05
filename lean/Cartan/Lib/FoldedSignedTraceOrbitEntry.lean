import Cartan.Lib.FoldedSignedTraceRayGradient
import Cartan.Lib.SlabPresentedOrbitEntries

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Cartan.FoldedSignedTraceOrbitEntry

open AngularCylinder FoldedSharpLevelCoordinates PresentedSlabRayFrame SlabPrincipalOrbitRates
open CoreSlabOrbitCoordinates FoldedCoreSlab CoreSlabMeridianRates FoldedSignedTraceRayGradient

set_option maxHeartbeats 1300000 in
theorem entry {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param sheet time label angle : ℝ} (model : Presentation param sectionMap height graph) (positive : 0 < param)
    (hs : IsSheet sheet) (frame : FoldedContactGram.Frame (Folded.sectionSlice sectionMap) param time label)
    (valid : label ∈ SharpContinuation.labels) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation) (pole : Fin 3)
    (foot : sliceGap (Folded.sectionSlice sectionMap time label) pole ≠ 0)
    (parallel : sliceGap (parallelSlice (Folded.sectionSlice sectionMap) time label angle) pole ≠ 0)
    (st : stretchAt (Folded.sectionSlice sectionMap) param time label angle pole.succ ≠ 0) :
    let points := Folded.sectionSlice sectionMap
    let pos := signedSite points param sheet time label angle rot
    let axis : Point 6 := (0,rotate rot (off pole))
    pairing (fderiv ℝ (grad graph.distance) pos axis) axis =
      -(Real.sin angle + (measureSlice points param time label).curv pole.succ * Real.cos angle) /
        stretchAt points param time label angle pole.succ := by
  let points := Folded.sectionSlice sectionMap
  let pos := signedSite points param sheet time label angle rot
  let point := parallelSlice points time label angle
  let normal := FoldedContactGram.ray points time label angle
  let scale := orbitScale pole point
  let normalScale := orbitScale pole normal
  let direction := rotate rot (off pole)
  let axis : Point 6 := (0,direction)
  let differential := fderiv ℝ (grad graph.distance) pos
  let turn := fun arg => rot * FoldedEndpointRotationArcs.rotation pole arg
  let curve := fun arg => signedSite points param sheet time label angle (turn arg)
  have nonzero : scale ≠ 0 := scale_ne parallel
  have start : curve 0 = pos := by dsimp only [curve,turn]; rw [rotation_start]
  have motion : HasDerivAt curve (scale • axis) 0 := by
    simpa only [axis,Prod.smul_mk,smul_zero] using
      (hasDerivAt_const (0:ℝ) (sheet * timeAt param time)).prodMk (placed_orbit_derivative rot pole point)
  have facts := ray_facts model positive hs time valid small rot
  have diff : DifferentiableAt ℝ (grad graph.distance) pos :=
    (gradSmoothAt (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1))).differentiableAt (by simp)
  have jet := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 motion start.symm
  have normalJet := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt 0 jet
  have eqn : (fun arg => (grad graph.distance (curve arg)).2) =ᶠ[𝓝 0] fun arg => place (turn arg) normal :=
    Eventually.of_forall fun arg => congrArg Prod.snd (signed_gradient model positive hs frame valid small (turn arg))
  have angular := normalJet.unique ((placed_orbit_derivative rot pole normal).congr_of_eventuallyEq eqn)
  change (differential (scale • axis)).2 = normalScale • direction at angular
  rw [map_smul] at angular
  have tested := congrArg (fun vec : Vec 6 => ⟪vec,direction⟫_ℝ) angular
  change ⟪scale • (differential axis).2,direction⟫_ℝ = ⟪normalScale • direction,direction⟫_ℝ at tested
  have dd : ⟪direction,direction⟫_ℝ = 1 := by simpa only [ite_true] using off_inner rot pole pole
  simp only [real_inner_smul_left,dd,mul_one] at tested
  have result : ⟪(differential axis).2,direction⟫_ℝ = normalScale / scale :=
    (eq_div_iff nonzero).mpr ((mul_comm ..).trans tested)
  change (differential axis).1 * 0 + ⟪(differential axis).2,direction⟫_ℝ = _
  rw [mul_zero,zero_add,result]
  exact parallel_scale_ratio pole foot st

end Cartan.FoldedSignedTraceOrbitEntry
