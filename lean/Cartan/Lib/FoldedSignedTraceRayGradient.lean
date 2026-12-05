import Cartan.Lib.FoldedSignedTraceRegularFrame
import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.FoldedLevelRayCalculus

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.FoldedSignedTraceRayGradient

open AngularCylinder FoldedCoreSlab FoldedSharpLevelCoordinates PresentedSlabRayFrame CoreSlabMeridianRates

abbrev signedSite (points : Field (Vec 3)) (param sheet time label angle : ℝ)
    (rotation : FoldedBindingDisk.Rotation) : Point 6 :=
  (sheet * timeAt param time, place rotation (parallelSlice points time label angle))

abbrev IsSheet (sheet : ℝ) := sheet = 1 ∨ sheet = -1

theorem signed_clock {param sheet : ℝ} (positive : 0 < param) (hs : IsSheet sheet) (time : ℝ) :
    |sheet * timeAt param time| = stripTime param (Real.exp time) := by
  have clockPos : 0 < timeAt param time := FoldedLevelRayCalculus.clock_pos positive time
  change |sheet * timeAt param time| = timeAt param time
  rcases hs with rfl | rfl <;> simp [abs_of_pos clockPos]

theorem ray_facts {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6} {param sheet label angle : ℝ}
    (pres : Presentation param sectionMap height graph) (positive : 0 < param) (hs : IsSheet sheet) (time : ℝ)
    (valid : label ∈ SharpContinuation.labels) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation) :
    let pos := signedSite (Folded.sectionSlice sectionMap) param sheet time label angle rot
    pos ∈ graph.tube ∧ ‖pos.2‖ = 1 ∧ graph.distance pos = angle := by
  have facts := pres.on_ray time label valid angle small rot _ (signed_clock positive hs time)
  exact ⟨facts.1,facts.2.1,facts.2.2.1⟩

theorem radial_motion {points : Field (Vec 3)} {param time label : ℝ}
    (frame : FoldedContactGram.Frame points param time label) (positive : 0 < param) (sheet angle : ℝ)
    (rot : FoldedBindingDisk.Rotation) :
    let rate := timeRate param time
    let sl := measureSlice points param time label
    let slide := slideAt points param time label angle
    HasDerivAt (fun arg => signedSite points param sheet arg label angle rot)
      (sheet * rate⁻¹, rate⁻¹ • (sl.speed • unitRay points time label angle rot + slide • along points time label rot)) time := by
  let liftMap := place rot
  have jet := liftMap.hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive angle)
  change HasDerivAt _ (liftMap ((timeRate param time)⁻¹ • ((measureSlice points param time label).speed •
    FoldedContactGram.ray points time label angle + slideAt points param time label angle • FoldedContactGram.tangent points time label))) _ at jet
  rw [map_smul,map_add,map_smul,map_smul] at jet
  exact ((time_derivative positive time).const_mul sheet).prodMk jet

set_option maxHeartbeats 1500000 in
theorem signed_gradient {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param sheet time label angle : ℝ} (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (hs : IsSheet sheet) (frame : FoldedContactGram.Frame (Folded.sectionSlice sectionMap) param time label)
    (valid : label ∈ SharpContinuation.labels) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation) :
    let points := Folded.sectionSlice sectionMap
    grad graph.distance (signedSite points param sheet time label angle rot) =
      (-(sheet * (measureSlice points param time label).speed),unitRay points time label angle rot) := by
  let points := Folded.sectionSlice sectionMap
  let pos := signedSite points param sheet time label angle rot
  let normal := unitRay points time label angle rot
  let tangent := along points time label rot
  let rate := timeRate param time
  let sl := measureSlice points param time label
  let slide := slideAt points param time label angle
  obtain ⟨nn,pn,tp,tn,_⟩ := placed_frame frame angle rot
  have turn : orbitRay sectionMap rot time label (angle+Real.pi/2) = normal := by
    change place rot (parallelSlice points time label (angle+Real.pi/2)) = place rot (FoldedContactGram.ray points time label angle)
    simp only [parallelSlice,FoldedContactGram.ray,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  have unit : ‖orbitRay sectionMap rot time label (angle+Real.pi/2)‖ = 1 := by
    rw [turn]; change ⟪normal,normal⟫_ℝ = 1 at nn
    rw [real_inner_self_eq_norm_sq] at nn
    nlinarith [norm_nonneg normal]
  have gn : (grad graph.distance pos).2 = normal :=
    (BindingLevelRayDifferential.at_ray pres time valid small rot (signed_clock positive hs time) unit).1.trans turn
  have facts := ray_facts pres positive hs time valid small rot
  have gd : DifferentiableAt ℝ graph.distance pos :=
    (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds facts.1)).differentiableAt (by simp)
  let velocity : Point 6 := (sheet * rate⁻¹,rate⁻¹ • (sl.speed • normal + slide • tangent))
  have motion : HasDerivAt (fun arg => signedSite points param sheet arg label angle rot) velocity time :=
    radial_motion frame positive sheet angle rot
  have fixed : (fun arg => graph.distance (signedSite points param sheet arg label angle rot)) =ᶠ[𝓝 time] fun _ => angle :=
    Eventually.of_forall fun arg => (ray_facts pres positive hs arg valid small rot).2.2
  have test := (gd.hasFDerivAt.comp_hasDerivAt time motion).unique ((hasDerivAt_const time angle).congr_of_eventuallyEq fixed)
  have orth : ⟪pos.2,velocity.2⟫_ℝ = 0 := by
    simp only [velocity,real_inner_smul_right,inner_add_right,show ⟪pos.2,normal⟫_ℝ = 0 from pn,
      show ⟪pos.2,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans tp,mul_zero,add_zero]
  change fderiv ℝ graph.distance pos velocity = 0 at test
  rw [← pairing_grad_apply gd velocity orth] at test
  simp only [pairing,velocity,gn,inner_add_right,real_inner_smul_right,
    show ⟪normal,normal⟫_ℝ = 1 from nn,show ⟪normal,tangent⟫_ℝ = 0 from (real_inner_comm ..).trans tn,
    mul_one,mul_zero,add_zero] at test
  have rp : 0 < rate := by dsimp [rate,timeRate]; positivity
  apply Prod.ext _ gn
  change (grad graph.distance pos).1 = -(sheet * sl.speed)
  field_simp [rp.ne'] at test
  rcases hs with h | h <;> rw [h] at test ⊢ <;> linarith only [test]

end Cartan.FoldedSignedTraceRayGradient
