import Cartan.Lib.FoldedDoubledRaySamples
import Cartan.Lib.FoldedSignedOrbitDistance
import Cartan.Lib.TimeFiberSmoothInverse

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedDoubledConeInverse

open AngularCylinder Folded FoldedCenterPreparation FoldedDoubledRayAtlas FoldedDoubledRaySamples FoldedSlabSpectralDistance
open FoldedSlabOrbitRecovery (Fiber fiberDomain)

abbrev Source := ℝ × Fiber

abbrev domain : Set Source := univ ×ˢ fiberDomain

def spatial (ray : RayMap) (site : Source) := ‖site.2.1‖ • ray (site.1,direction site.2.1,site.2.2)

abbrev cone (ray : RayMap) := TimeFiberSmoothInverse.map (spatial ray)

abbrev image (ray : RayMap) := cone ray '' domain

theorem fiber_open : IsOpen fiberDomain :=
  (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_Ioo.preimage continuous_snd)

theorem spatial_smooth {param : ℝ} {sectionMap : Field (Vec 4)} {ray : RayMap}
    (forward : Forward param sectionMap ray) : ContDiffOn ℝ ∞ (spatial ray) domain := by
  intro site member
  have nonzero : site.2.1 ≠ 0 := member.2.1
  have mat : ContDiffAt ℝ ∞ (fun p : Source => p.2.1) site := contDiffAt_fst.comp site contDiffAt_snd
  have normalized := FoldedRoundSectionRegularity.direction_smooth mat nonzero
  have unit : ‖direction site.2.1‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nonzero
  have near := (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).mem_nhds
    (show (site.1,direction site.2.1,site.2.2) ∈ {p : Source | p.2.1 ≠ 0} from norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
  have innerMap : ContDiffAt ℝ ∞ (fun p : Source => (p.1,direction p.2.1,p.2.2)) site :=
    contDiffAt_fst.prodMk (normalized.prodMk (contDiffAt_snd.comp site contDiffAt_snd))
  exact ((mat.norm ℝ nonzero).smul ((forward.smooth.contDiffAt near).comp site innerMap)).contDiffWithinAt

theorem cone_scaled (ray : RayMap) (time label height : ℝ) (rotation : FoldedBindingDisk.Rotation)
    {scale : ℝ} (positive : 0 < scale) : cone ray (time,scale • sourceDirection rotation label,height) =
      (time,scale • ray (time,sourceDirection rotation label,height)) := by
  have normEq : ‖scale • sourceDirection rotation label‖ = scale := by
    rw [norm_smul,source_unit,Real.norm_eq_abs,abs_of_pos positive,mul_one]
  have dirEq : direction (scale • sourceDirection rotation label) = sourceDirection rotation label := by
    rw [direction,normEq,inv_smul_smul₀ positive.ne']
  change (_,‖scale • sourceDirection rotation label‖ • ray (time,direction (scale • sourceDirection rotation label),height)) = _
  rw [normEq,dirEq]

theorem scaled_mem (time label : ℝ) {height scale : ℝ} (small : |height| < 1 / 2 ^ 22)
    (positive : 0 < scale) (rotation : FoldedBindingDisk.Rotation) :
    (time,scale • sourceDirection rotation label,height) ∈ domain :=
  ⟨mem_univ _,smul_ne_zero positive.ne' (source_ne_zero _ _),abs_lt.mp small⟩

theorem cone_unit (ray : RayMap) (time label height : ℝ) (rotation : FoldedBindingDisk.Rotation) :
    cone ray (time,sourceDirection rotation label,height) = (time,ray (time,sourceDirection rotation label,height)) := by
  simpa only [one_smul] using cone_scaled ray time label height rotation zero_lt_one

theorem unit_mem (time label : ℝ) {height : ℝ} (small : |height| < 1 / 2 ^ 22) (rotation : FoldedBindingDisk.Rotation) :
    (time,sourceDirection rotation label,height) ∈ domain := ⟨mem_univ _,source_ne_zero _ _,abs_lt.mp small⟩

variable {moving : MovingData} {param : ℝ} {rows : BandRows} {ray : RayMap}

theorem presented (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) (time : ℝ) {pair : Fiber} (member : pair ∈ fiberDomain) :
    ∃ label ∈ SharpContinuation.labels, ∃ rotation : FoldedBindingDisk.Rotation,
      pair.1 = ‖pair.1‖ • sourceDirection rotation label ∧
      spatial ray (time,pair) = ‖pair.1‖ • place rotation (sample moving rows param time (label,pair.2)) := by
  obtain ⟨label,valid,rotation,eqn⟩ := presentation member.1
  have scaled := cone_scaled ray time label pair.2 rotation (norm_pos_iff.mpr member.1)
  change pair.1 = ‖pair.1‖ • sourceDirection rotation label at eqn
  rw [← eqn,forward_sample positive tube cap buffer forward time valid (abs_lt.mpr member.2) rotation] at scaled
  exact ⟨label,valid,rotation,eqn,congrArg Prod.snd scaled⟩

theorem fiber_estimate (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) (time : ℝ) {anchor : Fiber} (member : anchor ∈ fiberDomain) :
    ∃ bound : ℝ, ∀ other ∈ fiberDomain, dist other anchor ≤ bound * dist (spatial ray (time,other)) (spatial ray (time,anchor)) := by
  obtain ⟨label,valid,left,sourceEq,leftEq⟩ := presented positive tube cap buffer forward time member
  have widen {offset : ℝ} (inside : offset ∈ Ioo (-(1 / 2 ^ 22)) (1 / 2 ^ 22)) : offset ∈ FoldedSquareTube.heights :=
    abs_le.mp (height_wide (abs_lt.mpr inside))
  obtain ⟨factor,nonneg,compare⟩ := FoldedSignedOrbitDistance.orbit_bound tube cap buffer (axis_bound param time)
    (anchor := (label,anchor.2)) ⟨valid,widen member.2⟩
  refine ⟨max (2 * factor + 1) (factor * (2 / ‖anchor.1‖)), ?_⟩
  intro other inside
  obtain ⟨second,nextValid,right,otherEq,rightEq⟩ := presented positive tube cap buffer forward time inside
  obtain ⟨directions,offsets⟩ := compare (second,other.2) ⟨nextValid,widen inside.2⟩ left right
  obtain ⟨matrices,angles⟩ := FoldedSlabScaledDistance.compare (norm_pos_iff.mpr inside.1) (norm_pos_iff.mpr member.1) nonneg
    (unit_direction second right) (sample_unit tube cap buffer time valid anchor.2 left)
    (sample_unit tube cap buffer time nextValid other.2 right) directions
  rw [dist_comm other anchor,dist_comm (spatial ray (time,other)),leftEq,rightEq,Prod.dist_eq]
  apply max_le
  · exact ((congrArg₂ dist sourceEq otherEq).le.trans matrices).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · exact (offsets.trans (mul_le_mul_of_nonneg_left angles nonneg)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)

structure Reader (ray : RayMap) where
  read : Point 6 → Source
  left : LeftInvOn read (cone ray) domain
  opened : IsOpen (image ray)
  smooth : ContDiffOn ℝ ∞ read (image ray)

theorem exists_reader (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) : Nonempty (Reader ray) := by
  obtain ⟨read,left,opened,smooth⟩ := TimeFiberSmoothInverse.smooth_inverse fiber_open
    (show Module.finrank ℝ Source = Module.finrank ℝ (Point 6) by simp [Source,Fiber,Point,Vec,Module.finrank_prod])
    (spatial_smooth forward) (fun time _ member => fiber_estimate positive tube cap buffer forward time member)
  exact ⟨⟨read,left,opened,smooth⟩⟩

end Cartan.FoldedDoubledConeInverse
