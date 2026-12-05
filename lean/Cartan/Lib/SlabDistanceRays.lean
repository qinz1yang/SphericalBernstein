import Cartan.Lib.FoldedSlabRayCoordinates
import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.FoldedLevelRayMotions

noncomputable section

open Set Filter Topology Real
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.SlabDistanceRays

open FoldedSlabRayCoordinates FoldedLevelRayMotions AngularCylinder

abbrev Band (time : ℝ) := exp time ∈ Ioo (1/4 : ℝ) 13
abbrev Allowed (angle : ℝ) := |angle| < (1 : ℝ)/2^22
abbrev Interior := Ioo (-(π/6)) (π/6)
abbrev position (sectionMap : Field (Vec 4)) (time label angle : ℝ) :=
  parallelSlice (Folded.sectionSlice sectionMap) time label angle

theorem direction_unit (label : ℝ) (rot : Rotation) : ‖matrixDirection label rot‖ = 1 := by
  change ‖frame.symm (conjugate rot (FoldedGraphDiagonal.circle label))‖ = 1
  rw [frame.symm.norm_map, Polar.norm_polar_conjugate, FoldedGraphDiagonal.circle_norm]

theorem direction_identity (label : ℝ) : matrixDirection label 1 = !₂[cos label,sin label,0,0,0] := by
  change frame.symm (conjugate 1 (frame _)) = _
  rw [FoldedGraphDiagonal.rotate_one, frame.symm_apply_apply]

theorem direction_smooth : ContDiff ℝ ∞ (fun label => matrixDirection label 1) := by
  simp_rw [direction_identity]
  apply contDiff_euclidean.mpr
  intro index
  fin_cases index <;> first | exact Real.contDiff_cos | exact Real.contDiff_sin | exact contDiff_const

theorem direction_presentation {vec : Vec 5} (nonzero : vec ≠ 0) :
    ∃ label ∈ SharpContinuation.labels, ∃ rot : Rotation, vec = ‖vec‖ • matrixDirection label rot := by
  have unit : ‖frame (direction vec)‖ = 1 := by
    rw [frame.norm_map]; exact NormedSpace.norm_normalize_eq_one_iff.mpr nonzero
  obtain ⟨label,valid,rot,rep⟩ := FoldedGraphChamber.unit_presentation _ unit
  refine ⟨label,valid,rot,?_⟩
  have eqn : direction vec = matrixDirection label rot := by
    change direction vec = frame.symm (conjugate rot (FoldedGraphDiagonal.circle label))
    rw [← rep,frame.symm_apply_apply]
  rw [← eqn]; exact (NormedSpace.norm_smul_normalize vec).symm

theorem domain_open : IsOpen domain := by
  have opened : IsOpen base :=
    (isOpen_Ioo.preimage (Real.continuous_exp.comp continuous_fst)).inter
      (isOpen_ne.preimage continuous_snd)
  exact opened.prod isOpen_Ioo

theorem source_mem {time label angle scale : ℝ} (radial : Band time) (bound : Allowed angle)
    (positive : 0 < scale) (rot : Rotation) :
    ((time,scale • matrixDirection label rot),angle) ∈ domain := by
  refine ⟨⟨radial,smul_ne_zero positive.ne' ?_⟩,abs_lt.mp bound⟩
  exact norm_ne_zero_iff.mp ((direction_unit label rot).trans_ne one_ne_zero)

variable {param : ℝ} {sectionMap : Field (Vec 4)} (chart : Chart param sectionMap)

theorem forward_ray {time label angle scale : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) (positive : 0 < scale) (rot : Rotation) :
    chart.forward ((time,scale • matrixDirection label rot),angle) =
      (FoldedCoreSlab.timeAt param time,scale • rotate rot (insert (position sectionMap time label angle))) := by
  rw [← orbit_as_rotate]
  exact (chart.ray_values time radial label valid angle bound rot).2 scale positive

theorem forward_one {time label angle : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) : chart.forward ((time,matrixDirection label 1),angle) =
      (FoldedCoreSlab.timeAt param time,insert (position sectionMap time label angle)) := by
  simpa only [one_smul,rotate_one] using forward_ray chart radial valid bound zero_lt_one (1 : Rotation)

theorem source_one {time label angle : ℝ} (radial : Band time) (bound : Allowed angle) :
    ((time,matrixDirection label 1),angle) ∈ domain := by
  simpa only [one_smul] using source_mem (label := label) radial bound zero_lt_one (1 : Rotation)

theorem read_one {time label angle : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) : chart.read (FoldedCoreSlab.timeAt param time,insert (position sectionMap time label angle))
      = ((time,matrixDirection label 1),angle) := by
  rw [← forward_one chart radial valid bound]; exact chart.left_inverse (source_one radial bound)

theorem image_one {time label angle : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) : (FoldedCoreSlab.timeAt param time,insert (position sectionMap time label angle))
      ∈ chart.forward '' domain := ⟨_,source_one radial bound,forward_one chart radial valid bound⟩

include chart in
theorem position_unit {time label angle : ℝ} (radial : Band time) (valid : label ∈ SharpContinuation.labels)
    (bound : Allowed angle) : ‖position sectionMap time label angle‖ = 1 := by
  have unit := (chart.ray_values time radial label valid angle bound (1 : Rotation)).1
  change ‖FoldedSharpLevelCoordinates.orbitRay sectionMap 1 time label angle‖ = 1 at unit
  rwa [orbit_as_rotate,rotate_one,insert.norm_map] at unit

theorem read_smooth {point : Point 6} (member : point ∈ chart.forward '' domain) :
    ContDiffAt ℝ ∞ chart.read point := chart.smooth_read.contDiffAt (chart.open_image.mem_nhds member)

theorem distance_smooth {point : Point 6} (member : point ∈ chart.forward '' domain) :
    ContDiffAt ℝ ∞ chart.distance point := (read_smooth chart member).snd

theorem image_presentation {point : Point 6} (member : point ∈ chart.forward '' domain) :
    ∃ time, Band time ∧ ∃ label ∈ SharpContinuation.labels, ∃ angle, Allowed angle ∧ ∃ rot : Rotation,
      ∃ scale > (0 : ℝ), point = (FoldedCoreSlab.timeAt param time,scale • rotate rot (insert (position sectionMap time label angle))) ∧
        chart.distance point = angle := by
  obtain ⟨⟨⟨time,vec⟩,angle⟩,inside,rfl⟩ := member
  obtain ⟨label,valid,rot,rep⟩ := direction_presentation inside.1.2
  have positive := norm_pos_iff.mpr inside.1.2
  have bound := abs_lt.mpr inside.2
  refine ⟨time,inside.1.1,label,valid,angle,bound,rot,‖vec‖,positive,?_,congrArg Prod.snd (chart.left_inverse inside)⟩
  exact (congrArg (fun arg => chart.forward ((time,arg),angle)) rep).trans
    (forward_ray chart inside.1.1 valid bound positive rot)

theorem image_rotate {time : ℝ} {vec : Vec 6} (member : (time,vec) ∈ chart.forward '' domain)
    (rot : Rotation) : (time,rotate rot vec) ∈ chart.forward '' domain ∧
      chart.distance (time,rotate rot vec) = chart.distance (time,vec) := by
  obtain ⟨logq,radial,label,valid,angle,bound,original,scale,positive,eqn,dist⟩ := image_presentation chart member
  have ht := congrArg Prod.fst eqn
  have hv := congrArg Prod.snd eqn
  change time = FoldedCoreSlab.timeAt param logq at ht
  change vec = scale • rotate original (insert (position sectionMap logq label angle)) at hv
  rw [dist,ht,hv,map_smul,rotate_mul,← forward_ray chart radial valid bound positive]
  have inside := source_mem (label := label) radial bound positive (rot * original)
  exact ⟨mem_image_of_mem _ inside,congrArg Prod.snd (chart.left_inverse inside)⟩

end Cartan.SlabDistanceRays
