import Cartan.Spec.folded_slab_angular_distance_unit
import Cartan.Lib.SlabDistanceMeridian
import Cartan.Lib.SlabDistanceSymmetry

noncomputable section

open Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open AngularCylinder FoldedSlabRayCoordinates FoldedLevelRayMotions SlabDistanceRays SlabDistanceMeridian

variable {param : ℝ} {sectionMap : Field (Vec 4)} (chart : Chart param sectionMap)

private theorem rotate_distance_gradient {time : ℝ} {vec : Vec 6} (member : (time,vec) ∈ chart.forward '' domain)
    (rot : Rotation) : (grad chart.distance (time,rotate rot vec)).2 = rotate rot (grad chart.distance (time,vec)).2 := by
  apply SlabDistanceSymmetry.rotate_grad
  · exact ((distance_smooth chart (image_rotate chart member rot).1).differentiableAt (by simp)).comp
      (f := fun arg : Vec 6 => (time,arg)) _ (by fun_prop)
  · have line : ContinuousAt (fun arg : Vec 6 => (time,arg)) vec := by fun_prop
    filter_upwards [line.eventually_mem (chart.open_image.mem_nhds member)] with arg inside
    exact (image_rotate chart inside rot).2

private theorem interior_distance_unit {time label angle : ℝ} (radial : Band time) (inside : label ∈ Interior)
    (bound : Allowed angle) : ‖(grad chart.distance (FoldedCoreSlab.timeAt param time,
      insert (position sectionMap time label angle))).2‖ = 1 := by
  let points := Folded.sectionSlice sectionMap
  let clock := FoldedCoreSlab.timeAt param time
  let pos := position sectionMap time label angle
  let site : Point 6 := (clock,insert pos)
  have valid := Ioo_subset_Icc_self inside
  have member : site ∈ chart.forward '' domain := image_one chart radial valid bound
  have unit : ‖pos‖ = 1 := position_unit chart radial valid bound
  have fixed (pole : Fin 3) : rotate (EquatorMeridianStabilizer.turnMotion pole) (grad chart.distance site).2 =
      (grad chart.distance site).2 := by
    have transport := rotate_distance_gradient chart member (EquatorMeridianStabilizer.turnMotion pole)
    rw [turn_insert] at transport
    exact transport.symm
  obtain ⟨vec,rep⟩ := SlabDistanceSymmetry.fixed_range _ fixed
  have frame := center_frame chart radial inside
  have normSite : ⟪site.2,site.2⟫_ℝ = 1 := by simp [site,insert.norm_map,unit]
  have radialTest := grad_radial_inner (field := chart.distance) normSite
  change ⟪(grad chart.distance site).2,insert pos⟫_ℝ = 0 at radialTest
  rw [← rep,LinearIsometry.inner_map_map,real_inner_comm] at radialTest
  have test {path : ℝ → Vec 3} {start value : ℝ} {vel : Vec 3} (atPos : path start = pos)
      (rate : HasDerivAt path vel start) (onSphere : ∀ᶠ arg in 𝓝 start, ‖path arg‖ = 1)
      (law : HasDerivAt (fun arg => chart.distance (clock,insert (path arg))) value start) : ⟪vec,vel⟫_ℝ = value := by
    have motion : HasDerivAt (fun arg => insert (path arg)) (insert vel) start :=
      insert.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt start rate
    have smooth : DifferentiableAt ℝ chart.distance (clock,insert (path start)) := by
      rw [atPos]; exact (distance_smooth chart member).differentiableAt (by simp)
    have sphere : ∀ᶠ arg in 𝓝 start, ‖insert (path arg)‖ = 1 := by simpa only [insert.norm_map] using onSphere
    have measured := SlabDistanceSymmetry.along_unit smooth motion sphere law
    rw [atPos] at measured
    change ⟪(grad chart.distance site).2,insert vel⟫_ℝ = value at measured
    rwa [← rep,LinearIsometry.inner_map_map] at measured
  have angles : ∀ᶠ arg in 𝓝 angle, Allowed arg := continuous_abs.continuousAt.eventually_lt continuousAt_const bound
  have normalTest := test rfl (FoldedLevelRayCalculus.amplitude_rate points time label angle)
    (angles.mono fun arg ha => position_unit chart radial valid ha)
    ((hasDerivAt_id angle).congr_of_eventuallyEq (angles.mono fun arg ha => congrArg Prod.snd (read_one chart radial valid ha)))
  let width := (measureSlice points param time label).length
  let stretch := (cos angle - (measureSlice points param time label).curv 0 * sin angle) * width
  let along := FoldedContactGram.tangent points time label
  have labelRate : HasDerivAt (fun arg => position sectionMap time arg angle) (stretch • along) label :=
    FoldedLevelRayCalculus.fixed_label_rate frame angle
  have nonzero := moving_label_nonzero chart radial inside bound labelRate
  have stretch_ne : stretch ≠ 0 := fun hz => nonzero (by rw [hz,zero_smul])
  have labelsNear : ∀ᶠ arg in 𝓝 label, arg ∈ SharpContinuation.labels :=
    eventually_of_mem (isOpen_Ioo.mem_nhds inside) fun _ ha => Ioo_subset_Icc_self ha
  have tangentTest := test rfl labelRate (labelsNear.mono fun arg hl => position_unit chart radial hl bound)
    ((hasDerivAt_const label angle).congr_of_eventuallyEq (labelsNear.mono fun arg hl => congrArg Prod.snd (read_one chart radial hl bound)))
  rw [real_inner_smul_right,mul_eq_zero] at tangentTest
  change ‖(grad chart.distance site).2‖ = 1
  rw [← rep,insert.norm_map]
  exact norm_of_tests frame radialTest ((real_inner_comm ..).trans normalTest)
    ((real_inner_comm ..).trans (tangentTest.resolve_left stretch_ne))

private theorem closed_distance_unit {time label angle : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) : ‖(grad chart.distance (FoldedCoreSlab.timeAt param time,
      insert (position sectionMap time label angle))).2‖ = 1 := by
  let src := fun arg : ℝ => ((time,matrixDirection arg 1),angle)
  let field := fun arg => ‖(grad chart.distance (chart.forward (src arg))).2‖
  have cont : Continuous field := by
    apply continuous_iff_continuousAt.mpr
    intro arg
    have hs : Continuous src := (continuous_const.prodMk direction_smooth.continuous).prodMk continuous_const
    have hm : src arg ∈ domain := source_one radial bound
    have hf := chart.smooth_forward.contDiffAt (domain_open.mem_nhds hm)
    have hg := gradSmoothAt (distance_smooth chart (mem_image_of_mem _ hm))
    exact (((hg.continuousAt.comp hf.continuousAt).comp hs.continuousAt).snd).norm
  have principal : MapsTo field Interior ({1} : Set ℝ) := by
    intro arg ha
    change ‖(grad chart.distance (chart.forward ((time,matrixDirection arg 1),angle))).2‖ = 1
    rw [forward_one chart radial (Ioo_subset_Icc_self ha) bound]
    exact interior_distance_unit chart radial ha bound
  have closureEq : closure Interior = SharpContinuation.labels := closure_Ioo (by linarith [pi_pos] : -(π/6) ≠ π/6)
  have closed := principal.closure_of_continuousOn cont.continuousOn
  rw [closureEq,closure_singleton] at closed
  have last := closed valid
  change ‖(grad chart.distance (chart.forward ((time,matrixDirection label 1),angle))).2‖ = 1 at last
  rwa [forward_one chart radial valid bound] at last

theorem folded_slab_angular_distance_unit : Cartan.Spec.folded_slab_angular_distance_unit := by
  intro param _ sectionMap chart point member unit
  obtain ⟨time,radial,label,valid,angle,bound,rot,scale,positive,rfl,_⟩ := image_presentation chart member
  have scaleOne : scale = 1 := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos positive,LinearIsometry.norm_map,
      position_unit chart radial valid bound,mul_one] using unit
  subst scale
  rw [one_smul,rotate_distance_gradient chart (image_one chart radial valid bound),LinearIsometry.norm_map]
  exact closed_distance_unit chart radial valid bound

end Cartan.Proof
