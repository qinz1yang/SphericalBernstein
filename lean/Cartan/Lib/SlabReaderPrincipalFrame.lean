import Cartan.Lib.SlabPresentedOrbitEntries
import Cartan.Lib.AngularCylinderFrameBasis
import Cartan.Lib.AngularCylinderCurveHessian
import Cartan.Lib.FoldedSlabDistanceFrame

noncomputable section

open Set Filter Topology Real
open scoped InnerProductSpace

namespace Cartan.SlabReaderPrincipalFrame

open AngularCylinder PresentedSlabRayFrame CoreSlabOrbitCoordinates CoreSlabMeridianRates
open SlabPrincipalOrbitRates SlabPresentedOrbitEntries FoldedChamberHessianFiber FoldedSlabDistanceFrame

theorem site_unit {points : Field (Vec 3)} {param time label : ℝ} (frame : FoldedContactGram.Frame points param time label)
    (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    ⟪(site points param time label angle rot).2,(site points param time label angle rot).2⟫_ℝ = 1 := by
  change ⟪lift rot false _,lift rot false _⟫_ℝ = 1
  rw [lift_inner]
  simp only [parallelSlice,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    frame.pointNormal,(real_inner_comm ..).trans frame.pointNormal,mul_zero,add_zero,zero_add]
  simp only [real_inner_self_eq_norm_sq,frame.pointUnit,frame.normalUnit,one_pow,mul_one]
  nlinarith only [sin_sq_add_cos_sq angle]

theorem axis_orthogonal {points : Field (Vec 3)} {param time label : ℝ}
    (frame : FoldedContactGram.Frame points param time label) (angle : ℝ) (rot : FoldedBindingDisk.Rotation)
    (index : Fin 4) :
    ⟪axes points time label rot index,(site points param time label angle rot).2⟫_ℝ = 0 ∧
    ⟪axes points time label rot index,unitRay points time label angle rot⟫_ℝ = 0 := by
  refine Fin.cases ?_ (fun pole => ?_) index
  · exact ⟨(placed_frame frame angle rot).2.2.1,(placed_frame frame angle rot).2.2.2.1⟩
  · exact ⟨off_place rot pole _,off_place rot pole _⟩

theorem spatial_basis {points : Field (Vec 3)} {param time label : ℝ} (frame : FoldedContactGram.Frame points param time label)
    (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    Orthonormal ℝ (Fin.cons (site points param time label angle rot).2
      (Fin.cons (unitRay points time label angle rot) (axes points time label rot))) :=
  frameBasisOrthonormal (axes_orthonormal frame rot) (site_unit frame angle rot)
    (placed_frame frame angle rot).1 (placed_frame frame angle rot).2.1
    (fun index => (axis_orthogonal frame angle rot index).1) (fun index => (axis_orthogonal frame angle rot index).2)

theorem angle_jet (points : Field (Vec 3)) (param time label angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => site points param time label arg rot) (0,unitRay points time label angle rot) angle :=
  (hasDerivAt_const _ _).prodMk ((place rot).hasFDerivAt.comp_hasDerivAt angle
    (((hasDerivAt_cos angle).smul_const _).add ((hasDerivAt_sin angle).smul_const _)))

theorem label_jet {points : Field (Vec 3)} {param time label : ℝ} (frame : FoldedContactGram.Frame points param time label)
    (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => site points param time arg angle rot)
      (((measureSlice points param time label).length * stretchAt points param time label angle 0) •
        ((0,along points time label rot) : Point 6)) label := by
  have jet := (place rot).hasFDerivAt.comp_hasDerivAt label (angular_derivative frame angle)
  rw [map_smul] at jet
  have raw : HasDerivAt (fun arg => site points param time arg angle rot)
      (0,((measureSlice points param time label).length * stretchAt points param time label angle 0) •
        along points time label rot) label := (hasDerivAt_const label (FoldedCoreSlab.timeAt param time)).prodMk jet
  exact raw.congr_deriv (by simp)

theorem time_jet {points : Field (Vec 3)} {param time label : ℝ} (frame : FoldedContactGram.Frame points param time label)
    (positive : 0 < param) (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => site points param arg label angle rot)
      ((timeRate param time)⁻¹ • (((1,0) : Point 6) + (measureSlice points param time label).speed •
        (0,unitRay points time label angle rot) + slideAt points param time label angle •
        (0,along points time label rot))) time := by
  have jet := (place rot).hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle)
  rw [map_smul,map_add,map_smul,map_smul] at jet
  have raw : HasDerivAt (fun arg => site points param arg label angle rot)
      ((timeRate param time)⁻¹,(timeRate param time)⁻¹ •
        ((measureSlice points param time label).speed • unitRay points time label angle rot +
        slideAt points param time label angle • along points time label rot)) time := (time_derivative positive time).prodMk jet
  exact raw.congr_deriv (by simp)

theorem orbit_jet (points : Field (Vec 3)) (param time label angle : ℝ) (rot : FoldedBindingDisk.Rotation)
    (pole : Fin 3) :
    HasDerivAt (fun arg => site points param time label angle (rot * FoldedEndpointRotationArcs.rotation pole arg))
      (orbitScale pole (parallelSlice points time label angle) • ((0,rotate rot (off pole)) : Point 6)) 0 := by
  simpa only [Prod.smul_mk,smul_zero] using (hasDerivAt_const (0:ℝ) (FoldedCoreSlab.timeAt param time)).prodMk
    (placed_orbit_derivative rot pole (parallelSlice points time label angle))

private theorem punctured_stretch (curvature angle : ℝ) :
    ∀ᶠ arg in 𝓝[≠] angle, cos arg - curvature * sin arg ≠ 0 := by
  have jet := (hasDerivAt_cos angle).sub ((hasDerivAt_sin angle).const_mul curvature)
  by_cases zero : cos angle - curvature * sin angle = 0
  · apply jet.eventually_ne
    intro flat
    have impossible : cos angle ^ 2 + sin angle ^ 2 = 0 := by
      linear_combination cos angle * zero - sin angle * flat
    linarith only [impossible,cos_sq_add_sin_sq angle]
  · exact (jet.continuousAt.eventually_ne zero).filter_mono nhdsWithin_le_nhds

variable {param : ℝ} {sectionMap : Field (Vec 4)} {distance : Point 6 → ℝ}

set_option maxHeartbeats 1800000 in
theorem reader_gradient (reader : ReadsPositive param sectionMap distance) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) {time label angle : ℝ}
    (radial : exp time ∈ Ioo (1/4 : ℝ) 13) (valid : label ∈ Ioo (0 : ℝ) (π/6)) (small : |angle| < 1/2^22)
    (rot : FoldedBindingDisk.Rotation) :
    let points := Folded.sectionSlice sectionMap
    grad distance (site points param time label angle rot) =
      (-(measureSlice points param time label).speed,unitRay points time label angle rot) := by
  let points := Folded.sectionSlice sectionMap
  let sl := measureSlice points param time label
  let pos := fun arg => site points param time label arg rot
  let normal := fun arg => unitRay points time label arg rot
  let tangent := along points time label rot
  let family := axes points time label rot
  have frame := regular_frame regular param time valid
  have readAt {xx zz aa : ℝ} (hx : exp xx ∈ Ioo (1/4 : ℝ) 13) (hz : zz ∈ Ioo (0 : ℝ) (π/6))
      (ha : |aa| < 1/2^22) (motion : FoldedBindingDisk.Rotation) :
      ContDiffAt ℝ 2 distance (site points param xx zz aa motion) ∧ distance (site points param xx zz aa motion) = aa :=
    reader xx hx zz hz aa ha motion
  have interior : ∀ᶠ arg in 𝓝 angle, |arg| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const small
  have stretches : ∀ᶠ arg in 𝓝[≠] angle, ∀ index : Fin 4, stretchAt points param time label arg index ≠ 0 :=
    Filter.eventually_all.mpr fun index => punctured_stretch (sl.curv index) angle
  have nearby : ∀ᶠ arg in 𝓝[≠] angle, grad distance (pos arg) = (-sl.speed,normal arg) := by
    filter_upwards [interior.filter_mono nhdsWithin_le_nhds,stretches] with arg inside nonzero
    let derivMap := fderiv ℝ distance (pos arg)
    let gradient := grad distance (pos arg)
    have diff := (readAt radial valid inside rot).1.differentiableAt (by norm_num)
    have measured {curve : ℝ → Point 6} {velocity : Point 6} {start value : ℝ}
        (jet : HasDerivAt curve velocity start) (base : curve start = pos arg)
        (law : HasDerivAt (fun step => distance (curve step)) value start) : derivMap velocity = value :=
      (diff.hasFDerivAt.comp_hasDerivAt_of_eq start jet base.symm).unique law
    have adj := placed_frame frame arg rot
    have unit := site_unit frame arg rot
    have angleLaw : (fun step => distance (pos step)) =ᶠ[𝓝 arg] id :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const inside).mono fun step hs => (readAt radial valid hs rot).2
    have normTest := measured (angle_jet points param time label arg rot) rfl ((hasDerivAt_id arg).congr_of_eventuallyEq angleLaw)
    have testN : ⟪gradient.2,normal arg⟫_ℝ = 1 := by
      simpa only [pairing,mul_zero,zero_add] using (pairing_grad_apply diff (0,normal arg) adj.2.1).trans normTest
    have labelLaw : (fun step => distance (site points param time step arg rot)) =ᶠ[𝓝 label] fun _ => arg :=
      eventually_of_mem (isOpen_Ioo.mem_nhds valid) fun step hs => (readAt radial hs inside rot).2
    have labelTest := measured (label_jet frame arg rot) rfl ((hasDerivAt_const label arg).congr_of_eventuallyEq labelLaw)
    change (derivMap (_ • _)) = 0 at labelTest
    rw [map_smul,smul_eq_mul] at labelTest
    have testA (index : Fin 4) : ⟪gradient.2,family index⟫_ℝ = 0 := by
      have val : derivMap (0,family index) = 0 := by
        refine Fin.cases ?_ (fun pole => ?_) index
        · exact (mul_eq_zero.mp labelTest).resolve_left (mul_ne_zero frame.positive.ne' (nonzero 0))
        · let turn := fun step => rot * FoldedEndpointRotationArcs.rotation pole step
          have fixed : (fun step => distance (site points param time label arg (turn step))) =ᶠ[𝓝 0] fun _ => arg :=
            Eventually.of_forall fun step => (readAt radial valid inside (turn step)).2
          have orbitTest := measured (orbit_jet points param time label arg rot pole) (by rw [rotation_start])
            ((hasDerivAt_const 0 arg).congr_of_eventuallyEq fixed)
          rw [map_smul,smul_eq_mul] at orbitTest
          apply (mul_eq_zero.mp orbitTest).resolve_left
          apply scale_ne
          have gap : 0 < sliceGap (points time label) pole := (regular.2 time label valid).2.2 pole
          rw [FoldedBufferedVolumeRatio.parallel_gap]
          have st : cos arg - (-(sliceGap (sliceNormal points time label) pole) / sliceGap (points time label) pole) * sin arg ≠ 0 := nonzero pole.succ
          convert mul_ne_zero st gap.ne' using 1
          field_simp [gap.ne'] <;> ring
      simpa only [pairing,mul_zero,zero_add] using (pairing_grad_apply diff (0,family index)
        ((real_inner_comm ..).trans (axis_orthogonal frame arg rot index).1)).trans val
    have expansion := (fullFrameBasis (spatial_basis frame arg rot)).sum_repr' gradient.2
    simp only [fullFrameBasis,OrthonormalBasis.coe_mk] at expansion
    rw [Fin.sum_univ_succ] at expansion
    conv_lhs at expansion => arg 2; rw [Fin.sum_univ_succ]
    have gn : gradient.2 = normal arg := by
      have radialTest := grad_radial_inner (field := distance) unit
      change ⟪gradient.2,(pos arg).2⟫_ℝ = 0 at radialTest
      simp only [Fin.cons_zero,Fin.cons_succ] at expansion
      change ⟪(pos arg).2,gradient.2⟫_ℝ • (pos arg).2 + (⟪normal arg,gradient.2⟫_ℝ • normal arg +
        ∑ index, ⟪family index,gradient.2⟫_ℝ • family index) = gradient.2 at expansion
      have testFam (index) : ⟪family index,gradient.2⟫_ℝ = 0 := (real_inner_comm ..).trans (testA index)
      simpa only [(real_inner_comm ..).trans radialTest,(real_inner_comm ..).trans testN,testFam,zero_smul,
        one_smul,Finset.sum_const_zero,zero_add,add_zero] using expansion.symm
    have timeLaw : (fun step => distance (site points param step label arg rot)) =ᶠ[𝓝 time] fun _ => arg :=
      (continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)).mono fun step hs => (readAt hs valid inside rot).2
    have timeTest := measured (time_jet frame positive arg rot) rfl ((hasDerivAt_const time arg).congr_of_eventuallyEq timeLaw)
    change derivMap ((timeRate param time)⁻¹ • (((1,0) : Point 6) + sl.speed • (0,normal arg) +
      slideAt points param time label arg • (0,tangent))) = 0 at timeTest
    rw [map_smul,map_add,map_add,map_smul,map_smul] at timeTest
    have rp : 0 < timeRate param time := by unfold timeRate; positivity
    have merid := (mul_eq_zero.mp labelTest).resolve_left (mul_ne_zero frame.positive.ne' (nonzero 0))
    change derivMap (0,tangent) = 0 at merid
    change derivMap (0,normal arg) = 1 at normTest
    have clock := (mul_eq_zero.mp timeTest).resolve_left (inv_ne_zero rp.ne')
    change derivMap (1,0) + sl.speed * derivMap (0,normal arg) + _ * derivMap (0,tangent) = 0 at clock
    rw [normTest,merid,mul_one,mul_zero,add_zero] at clock
    exact Prod.ext (show derivMap (1,0) = -sl.speed by linarith only [clock]) gn
  have coord := angle_jet points param time label angle rot
  have gradCont : ContinuousAt (fun arg => grad distance (pos arg)) angle :=
    (gradDifferentiableAt_of_contDiffTwo (readAt radial valid small rot).1).continuousAt.comp (f := pos) coord.continuousAt
  have ncont : ContinuousAt normal angle := (place rot).continuous.continuousAt.comp
    (continuous_sin.continuousAt.neg.smul continuousAt_const |>.add
      (continuous_cos.continuousAt.smul continuousAt_const))
  have equal : (fun arg => grad distance (pos arg)) =ᶠ[𝓝[≠] angle] fun arg => (-sl.speed,normal arg) := nearby
  exact tendsto_nhds_unique (gradCont.tendsto.mono_left nhdsWithin_le_nhds)
    (((continuousAt_const.prodMk ncont).tendsto.mono_left nhdsWithin_le_nhds).congr' equal.symm)

end Cartan.SlabReaderPrincipalFrame
