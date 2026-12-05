import Cartan.Lib.FoldedDoubledConeInverse
import Cartan.Lib.ClosedMeridianDistanceGradient

noncomputable section

open Set hiding image
open Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedDoubledReaderLaws

open AngularCylinder Folded FoldedCenterPreparation FoldedDoubledRayAtlas FoldedDoubledRaySamples
  FoldedDoubledConeInverse FoldedLevelRayMotions

set_option backward.isDefEq.respectTransparency false

variable {ray : RayMap} (reader : Reader ray)

def distance (point : Point 6) := (reader.read point).2.2

def foot (point : Point 6) : Point 5 := (point.1,direction (reader.read point).2.1)

theorem read_mem {point : Point 6} (member : point ∈ image ray) : reader.read point ∈ domain := by
  obtain ⟨source,inside,rfl⟩ := member
  rwa [reader.left inside]

theorem distance_smooth : ContDiffOn ℝ ∞ (distance reader) (image ray) := reader.smooth.snd.snd

theorem foot_smooth : ContDiffOn ℝ ∞ (foot reader) (image ray) := by
  intro point member
  have mat := (reader.smooth.contDiffAt (reader.opened.mem_nhds member)).snd.fst
  exact (contDiffAt_fst.prodMk (FoldedRoundSectionRegularity.direction_smooth mat (read_mem reader member).2.1)).contDiffWithinAt

theorem foot_valid : MapsTo (foot reader) (image ray) puncturedBase := by
  intro point member
  have unit : ‖direction (reader.read point).2.1‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (read_mem reader member).2.1
  exact norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)

theorem scaled_reads (time label : ℝ) {height scale : ℝ} (small : |height| < 1 / 2 ^ 22)
    (positive : 0 < scale) (rotation : Rotation) :
    let point : Point 6 := (time, scale • ray (time,sourceDirection rotation label,height))
    point ∈ image ray ∧ reader.read point = (time,scale • sourceDirection rotation label,height) := by
  intro point
  have inside := scaled_mem time label small positive rotation
  have value := cone_scaled ray time label height rotation positive
  exact ⟨⟨_,inside,value⟩,(congrArg reader.read value).symm.trans (reader.left inside)⟩

theorem unit_reads (time label : ℝ) {height : ℝ} (small : |height| < 1 / 2 ^ 22) (rotation : Rotation) :
    let point : Point 6 := (time,ray (time,sourceDirection rotation label,height))
    point ∈ image ray ∧ reader.read point = (time,sourceDirection rotation label,height) := by
  simpa only [one_smul] using scaled_reads reader time label small zero_lt_one rotation

theorem presentation {point : Point 6} (member : point ∈ image ray) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation : Rotation, ∃ height scale : ℝ,
      |height| < 1 / 2 ^ 22 ∧ 0 < scale ∧ point.2 = scale • ray (point.1,sourceDirection rotation label,height) ∧
      reader.read point = (point.1,scale • sourceDirection rotation label,height) := by
  obtain ⟨⟨time,mat,height⟩,inside,rfl⟩ := member
  obtain ⟨label,valid,rotation,sourceEq⟩ := FoldedSlabSpectralDistance.presentation inside.2.1
  change mat = ‖mat‖ • sourceDirection rotation label at sourceEq
  have positive := norm_pos_iff.mpr inside.2.1
  have eqn := cone_scaled ray time label height rotation positive
  rw [← sourceEq] at eqn
  exact ⟨label,valid,rotation,height,‖mat‖,abs_lt.mpr inside.2.2,positive,congrArg Prod.snd eqn,
    (reader.left inside).trans (congrArg (fun matrix : Vec 5 => (time,matrix,height)) sourceEq)⟩

theorem reflect_reads {param : ℝ} {sectionMap : Field (Vec 4)} (forward : Forward param sectionMap ray)
    {point : Point 6} (member : point ∈ image ray) : reflectTime point ∈ image ray ∧
      distance reader (reflectTime point) = distance reader point ∧ foot reader (reflectTime point) = reflectTime (foot reader point) := by
  obtain ⟨⟨time,mat,height⟩,inside,rfl⟩ := member
  have next : (-time,mat,height) ∈ domain := ⟨mem_univ _,inside.2⟩
  have eqn : reflectTime (cone ray (time,mat,height)) = cone ray (-time,mat,height) := by
    simp only [cone,spatial,TimeFiberSmoothInverse.map,reflectTime,forward.even]
  rw [eqn]
  exact ⟨mem_image_of_mem _ next, by simp only [distance,reader.left next,reader.left inside],
    by simp only [foot,reader.left next,reader.left inside]; rfl⟩

variable {moving : MovingData} {param : ℝ} {rows : BandRows}
  (positive : 0 < param) (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
  (buffer : SectionBuffer (roundSection moving rows)) (forward : Forward param (roundSection moving rows) ray)

include positive tube cap buffer forward in
theorem unit_value (time : ℝ) {label height : ℝ} (valid : label ∈ SharpContinuation.labels)
    (small : |height| < 1 / 2 ^ 22) (rotation : Rotation) : ‖ray (time,sourceDirection rotation label,height)‖ = 1 := by
  rw [forward_sample positive tube cap buffer forward time valid small rotation]
  exact sample_unit tube cap buffer time valid height rotation

include reader positive tube cap buffer forward in
theorem normalized {point : Point 6} (member : point ∈ image ray) :
    point.2 ≠ 0 ∧ (point.1,direction point.2) ∈ image ray := by
  obtain ⟨label,valid,rotation,height,scale,small,scalePos,eqn,_⟩ := presentation reader member
  let unit := ray (point.1,sourceDirection rotation label,height)
  have one : ‖unit‖ = 1 := unit_value positive tube cap buffer forward point.1 valid small rotation
  have size : ‖point.2‖ = scale := by rw [eqn,norm_smul,one,Real.norm_eq_abs,abs_of_pos scalePos,mul_one]
  refine ⟨norm_ne_zero_iff.mp (size.trans_ne scalePos.ne'),?_⟩
  rw [direction,size,eqn,inv_smul_smul₀ scalePos.ne']
  exact (unit_reads reader point.1 label small rotation).1

include reader positive tube cap buffer forward in
theorem unit_presentation {point : Point 6} (member : point ∈ image ray) (unit : ‖point.2‖ = 1) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation height, |height| < 1 / 2 ^ 22 ∧
      point.2 = ray (point.1,sourceDirection rotation label,height) := by
  obtain ⟨label,valid,rotation,height,scale,small,scalePos,eqn,_⟩ := presentation reader member
  have one := unit_value positive tube cap buffer forward point.1 valid small rotation
  rw [eqn,norm_smul,one,Real.norm_eq_abs,abs_of_pos scalePos,mul_one] at unit
  exact ⟨label,valid,rotation,height,small,by simpa only [unit,one_smul] using eqn⟩

include positive tube cap buffer forward in
theorem motion_reads (time : ℝ) {label height scale : ℝ} (valid : label ∈ SharpContinuation.labels)
    (small : |height| < 1 / 2 ^ 22) (scalePos : 0 < scale) (rotation : Rotation) :
    let point : Point 6 := (time,scale • rotate rotation (insert (sample moving rows param time (label,height))))
    point ∈ image ray ∧ distance reader point = height := by
  have facts := scaled_reads reader time label small scalePos rotation
  dsimp only at facts ⊢
  rw [forward_sample positive tube cap buffer forward time valid small rotation,place_eq_motion] at facts
  exact ⟨facts.1,congrArg (fun source : Source => source.2.2) facts.2⟩

include positive tube cap buffer forward in
theorem rotate_image {time : ℝ} {mat : Vec 6} (member : (time,mat) ∈ image ray) (rotation : Rotation) :
    (time,rotate rotation mat) ∈ image ray ∧ distance reader (time,rotate rotation mat) = distance reader (time,mat) := by
  obtain ⟨label,valid,original,height,scale,small,scalePos,eqn,readEq⟩ := presentation reader member
  have value : distance reader (time,mat) = height := congrArg (fun source : Source => source.2.2) readEq
  change mat = scale • ray (time,sourceDirection original label,height) at eqn
  rw [forward_sample positive tube cap buffer forward time valid small original,place_eq_motion] at eqn
  rw [value,eqn,map_smul,rotate_mul]
  exact motion_reads reader positive tube cap buffer forward time valid small scalePos (rotation * original)

include positive tube cap buffer forward in
theorem rotate_gradient {time : ℝ} {mat : Vec 6} (member : (time,mat) ∈ image ray) (rotation : Rotation) :
    (grad (distance reader) (time,rotate rotation mat)).2 = rotate rotation (grad (distance reader) (time,mat)).2 := by
  apply SlabDistanceSymmetry.rotate_grad
  · exact (((distance_smooth reader).contDiffAt (reader.opened.mem_nhds
      (rotate_image reader positive tube cap buffer forward member rotation).1)).differentiableAt (by simp)).comp
      (f := fun arg : Vec 6 => (time,arg)) _ (by fun_prop)
  · have line : ContinuousAt (fun arg : Vec 6 => (time,arg)) mat := by fun_prop
    filter_upwards [line.eventually_mem (reader.opened.mem_nhds member)] with arg inside
    exact (rotate_image reader positive tube cap buffer forward inside rotation).2

include positive tube cap buffer forward in
private theorem base_reads (time : ℝ) {label height : ℝ} (valid : label ∈ SharpContinuation.labels)
    (small : |height| < 1 / 2 ^ 22) :
    (time,insert (sample moving rows param time (label,height))) ∈ image ray ∧
    distance reader (time,insert (sample moving rows param time (label,height))) = height := by
  simpa only [one_smul,rotate_one] using motion_reads reader positive tube cap buffer forward time valid small zero_lt_one 1

include positive tube cap buffer forward in
private theorem base_plane (time : ℝ) {pos : Vec 3} (member : (time,insert pos) ∈ image ray) :
    ∃ vec, insert vec = (grad (distance reader) (time,insert pos)).2 := by
  apply SlabDistanceSymmetry.fixed_range
  intro pole
  have eqn := rotate_gradient reader positive tube cap buffer forward member (EquatorMeridianStabilizer.turnMotion pole)
  rw [turn_insert] at eqn
  exact eqn.symm

set_option maxHeartbeats 900000 in
include positive tube cap buffer forward in
private theorem base_gradient (time : ℝ) {label height : ℝ} (valid : label ∈ SharpContinuation.labels)
    (small : |height| < 1 / 2 ^ 22) : ‖(grad (distance reader) (time,insert (sample moving rows param time (label,height)))).2‖ = 1 := by
  have base (arg offset : ℝ) (ha : arg ∈ SharpContinuation.labels) (hs : |offset| < 1 / 2 ^ 22) :=
    base_reads reader positive tube cap buffer forward time ha hs
  have member := (base label height valid small).1
  have smooth := ((distance_smooth reader).contDiffAt (reader.opened.mem_nhds member)).differentiableAt (by simp)
  have plane := base_plane reader positive tube cap buffer forward time member
  dsimp only [sample,FoldedSquareTube.strip] at base smooth plane ⊢
  refine ClosedMeridianDistanceGradient.norm_at (field := distance reader) (clock := time)
    (points := FoldedSignedAxialSlice.signedAngular moving rows) (axis := compactAxis param time) (label := label) (height := height)
    (sample_frame tube cap buffer time valid) valid small
    (FoldedSignedParallelCoordinates.stretch_signed buffer (axis_bound param time) valid (height_wide small)) ?_ ?_ smooth plane
  · intro arg ha offset
    simpa only [place_eq_motion,LinearIsometry.norm_map,sample,FoldedSquareTube.strip] using sample_unit tube cap buffer time ha offset 1
  · exact fun arg ha offset hs => (base arg offset ha hs).2

include positive tube cap buffer forward in
theorem gradient_unit {point : Point 6} (member : point ∈ image ray) (unit : ‖point.2‖ = 1) :
    ‖(grad (distance reader) point).2‖ = 1 := by
  rcases point with ⟨time,mat⟩
  obtain ⟨label,valid,rotation,height,small,eqn⟩ := unit_presentation reader positive tube cap buffer forward member unit
  let pos := sample moving rows param time (label,height)
  have value : mat = rotate rotation (insert pos) := eqn.trans
    ((forward_sample positive tube cap buffer forward time valid small rotation).trans (place_eq_motion rotation pos))
  have base := (base_reads reader positive tube cap buffer forward time valid small).1
  have transport := rotate_gradient reader positive tube cap buffer forward (mat := insert pos) base rotation
  rw [value,transport,LinearIsometry.norm_map]
  exact base_gradient reader positive tube cap buffer forward time valid small

end Cartan.FoldedDoubledReaderLaws
