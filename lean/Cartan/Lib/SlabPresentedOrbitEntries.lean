import Cartan.Lib.PresentedSlabRayFrame
import Cartan.Lib.SlabPrincipalOrbitRates

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Cartan.SlabPresentedOrbitEntries

open AngularCylinder PresentedSlabRayFrame SlabPrincipalOrbitRates CoreSlabOrbitCoordinates
open FoldedCoreSlab CoreSlabMeridianRates FoldedChamberHessianFiber

abbrev axes (points : Field (Vec 3)) (time label : ℝ) (rot : FoldedBindingDisk.Rotation) : Fin 4 → Vec 6 :=
  Fin.cons (along points time label rot) (fun pole => rotate rot (off pole))

theorem axes_orthonormal {points : Field (Vec 3)} {param time label : ℝ}
    (frame : FoldedContactGram.Frame points param time label) (rot : FoldedBindingDisk.Rotation) :
    Orthonormal ℝ (axes points time label rot) := by
  apply orthonormal_iff_ite.mpr
  intro first second
  refine Fin.cases ?_ (fun pole => ?_) first <;> refine Fin.cases ?_ (fun other => ?_) second
  · simpa only [axes,Fin.cons_zero,ite_true] using (placed_frame frame 0 rot).2.2.2.2
  · simp only [axes,Fin.cons_zero,Fin.cons_succ,ite_eq_right (Fin.succ_ne_zero other).symm]
    exact (real_inner_comm ..).trans (off_place rot other (FoldedContactGram.tangent points time label))
  · simp only [axes,Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,ite_false]; exact off_place ..
  · simpa only [axes,Fin.cons_succ,Fin.succ_inj] using off_inner rot pole other

set_option maxHeartbeats 1200000 in
theorem orbit_entry {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param time label angle : ℝ} (model : Presents param sectionMap height graph) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (small : |angle| ≤ 1/2^23) (rot : FoldedBindingDisk.Rotation)
    (budget : (dataAt (Folded.sectionSlice sectionMap) param time label).WithinBudget) (pole : Fin 3) :
    let points := Folded.sectionSlice sectionMap
    let pos := site points param time label angle rot
    let axis : Point 6 := (0,rotate rot (off pole))
    pairing (fderiv ℝ (grad graph.distance) pos axis) axis =
      -(Real.sin angle + (measureSlice points param time label).curv pole.succ * Real.cos angle) /
        stretchAt points param time label angle pole.succ := by
  let points := Folded.sectionSlice sectionMap
  let pos := site points param time label angle rot
  let point := parallelSlice points time label angle
  let normal := FoldedContactGram.ray points time label angle
  let scale := orbitScale pole point
  let normalScale := orbitScale pole normal
  let direction := rotate rot (off pole)
  let axis : Point 6 := (0,direction)
  let differential := fderiv ℝ (grad graph.distance) pos
  let turn := fun arg => rot * FoldedEndpointRotationArcs.rotation pole arg
  let curve := fun arg => site points param time label angle (turn arg)
  have bound : |angle| < 1/2^22 := small.trans_lt (by norm_num)
  have gaps := (regular.2 time label valid).2.2
  have nonzero : scale ≠ 0 := scale_ne (distinct budget small gaps pole).ne'
  have start : curve 0 = pos := by dsimp only [curve,turn]; rw [rotation_start]
  have motion : HasDerivAt curve (scale • axis) 0 := by
    simpa only [axis,Prod.smul_mk,smul_zero] using
      (hasDerivAt_const (0:ℝ) (timeAt param time)).prodMk (placed_orbit_derivative rot pole point)
  have facts := ray_values model radial valid bound rot
  have diff : DifferentiableAt ℝ (grad graph.distance) pos :=
    (gradSmoothAt (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1))).differentiableAt (by simp)
  have jet := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 motion start.symm
  have normalJet := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt 0 jet
  have eqn : (fun arg => (grad graph.distance (curve arg)).2) =ᶠ[𝓝 0] fun arg => place (turn arg) normal :=
    Eventually.of_forall fun arg => congrArg Prod.snd (distance_gradient model positive regular radial valid bound (turn arg))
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
  exact parallel_scale_ratio pole (gaps pole).ne' (lt_of_lt_of_le (by norm_num) (half_stretch budget small pole.succ)).ne'

end Cartan.SlabPresentedOrbitEntries
