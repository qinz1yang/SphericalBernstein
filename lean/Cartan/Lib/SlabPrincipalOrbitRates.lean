import Cartan.Lib.CoreSlabOrbitCoordinates
import Cartan.Lib.CoreSlabMeridianRates

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.SlabPrincipalOrbitRates

open CoreSlabOrbitCoordinates BindingCayleyColumns FoldedEndpointRotationArcs

def orbitScale (pole : Fin 3) (vec : Vec 3) :=
  difference pole (Polar.eigenvalues !₂[vec 0,vec 1,0,vec 2]) * √2

theorem scale_ratio (pole : Fin 3) (normal point : Vec 3) :
    orbitScale pole normal / orbitScale pole point = sliceGap normal pole / sliceGap point pole := by
  unfold orbitScale
  rw [mul_div_mul_right _ _ (by positivity : (√2 : ℝ) ≠ 0)]
  exact gap_ratio pole !₂[normal 0,normal 1,0,normal 2] !₂[point 0,point 1,0,point 2]

theorem scale_ne {pole : Fin 3} {vec : Vec 3} (nz : sliceGap vec pole ≠ 0) : orbitScale pole vec ≠ 0 := by
  have eqn := scale_ratio pole vec vec
  intro zero
  simp [zero,nz] at eqn

set_option maxHeartbeats 800000 in
theorem placed_orbit_derivative (rot : FoldedBindingDisk.Rotation) (pole : Fin 3) (vec : Vec 3) :
    HasDerivAt (fun arg => lift (rot * rotation pole arg) false vec)
      (orbitScale pole vec • rotate rot (off pole)) 0 := by
  let values := Polar.eigenvalues !₂[vec 0,vec 1,0,vec 2]
  let delta := difference pole values
  let curve := fun arg => (rotation pole arg).val * Matrix.diagonal values * (rotation pole arg).valᵀ
  have jet := rotation_jet pole values
  have measured := observe.hasFDerivAt.comp_hasDerivAt 0 (jet.velocity.prodMk (hasDerivAt_const 0 (vec 2)))
  change HasDerivAt (fun arg => observe (curve arg,vec 2)) (observe (delta • offAxis pole,0)) 0 at measured
  have curveEq (arg : ℝ) : rotate (rotation pole arg) (insertMeridian vec) = observe (curve arg,vec 2) := by
    have diag := Polar.section_frame_diagonal !₂[vec 0,vec 1,0,vec 2]
    change frameMatrix !₂[vec 0,vec 1,0,0,0] = Matrix.diagonal values at diag
    dsimp only [curve]; rw [← diag]
    ext idx; fin_cases idx <;> rfl
  have observed : observe (delta • offAxis pole,0) = orbitScale pole vec • off pole := by
    change _ = (delta * √2) • off pole
    ext idx; fin_cases pole <;> fin_cases idx <;>
      simp [observe,offAxis,off,Fin.natAdd,PiLp.single_apply] <;> ring
  rw [← funext curveEq,observed] at measured
  have composed := (rotate rot).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 measured
  change HasDerivAt (fun arg => rotate rot (rotate (rotation pole arg) (insertMeridian vec)))
    (rotate rot (orbitScale pole vec • off pole)) 0 at composed
  change HasDerivAt (fun arg => rotate (rot * rotation pole arg) (insertMeridian vec)) _ 0
  simpa only [rotate_product,map_smul] using composed

theorem rotation_start (rot : FoldedBindingDisk.Rotation) (pole : Fin 3) :
    rot * rotation pole 0 = rot := by
  suffices rotation pole 0 = 1 by rw [this,mul_one]
  apply Subtype.ext
  change FoldedEndpointRotationArcs.plane pole (Real.cos 0) (Real.sin 0) = (1 : Mat)
  ext row col
  fin_cases pole <;> fin_cases row <;> fin_cases col <;>
    norm_num [FoldedEndpointRotationArcs.plane,Matrix.one_apply]

theorem off_inner (rot : FoldedBindingDisk.Rotation) (first second : Fin 3) :
    ⟪rotate rot (off first),rotate rot (off second)⟫_ℝ = if first = second then 1 else 0 := by
  rw [LinearIsometryEquiv.inner_map_map]
  fin_cases first <;> fin_cases second <;> norm_num [off,EuclideanSpace.inner_single_right,PiLp.single_apply,Fin.natAdd]

theorem off_place (rot : FoldedBindingDisk.Rotation) (pole : Fin 3) (vec : Vec 3) :
    ⟪rotate rot (off pole),lift rot false vec⟫_ℝ = 0 := by
  change ⟪rotate rot (off pole),rotate rot (insertMeridian vec)⟫_ℝ = 0
  rw [LinearIsometryEquiv.inner_map_map,real_inner_comm]
  fin_cases pole <;> simp [off,EuclideanSpace.inner_single_right,insertMeridian,Fin.natAdd]

theorem parallel_scale_ratio {points : Field (Vec 3)} {param time label angle : ℝ} (pole : Fin 3)
    (gap : sliceGap (points time label) pole ≠ 0)
    (st : CoreSlabMeridianRates.stretchAt points param time label angle pole.succ ≠ 0) :
    let sl := measureSlice points param time label
    orbitScale pole (FoldedContactGram.ray points time label angle) / orbitScale pole (parallelSlice points time label angle) =
      -(Real.sin angle + sl.curv pole.succ * Real.cos angle) /
        CoreSlabMeridianRates.stretchAt points param time label angle pole.succ := by
  rw [scale_ratio,FoldedBufferedVolumeRatio.parallel_gap]
  let pointGap := sliceGap (points time label) pole
  let normalGap := sliceGap (sliceNormal points time label) pole
  have rayGap : sliceGap (FoldedContactGram.ray points time label angle) pole =
      -Real.sin angle * pointGap + Real.cos angle * normalGap := by
    fin_cases pole <;> simp [FoldedContactGram.ray,pointGap,normalGap,sliceGap,Cartan.gap] <;> ring
  rw [rayGap]
  let curvature := (measureSlice points param time label).curv pole.succ
  have scaled : curvature * pointGap = -normalGap := by
    change (-normalGap / pointGap) * pointGap = -normalGap; exact div_mul_cancel₀ _ gap
  change _ / (Real.cos angle * pointGap + Real.sin angle * normalGap) =
    -(Real.sin angle + curvature * Real.cos angle) / (Real.cos angle - curvature * Real.sin angle)
  rw [show Real.cos angle * pointGap + Real.sin angle * normalGap =
      (Real.cos angle - curvature * Real.sin angle) * pointGap by linear_combination Real.sin angle * scaled]
  have sg : Real.cos angle - curvature * Real.sin angle ≠ 0 := st
  rw [div_eq_div_iff (mul_ne_zero sg gap) sg]
  linear_combination (Real.cos angle - curvature * Real.sin angle) * Real.cos angle * scaled

end Cartan.SlabPrincipalOrbitRates
