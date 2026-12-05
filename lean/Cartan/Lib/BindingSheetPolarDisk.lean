import Cartan.Lib.BindingSheetDiskCoverage
import Cartan.Spec.folded_gate_binding_polar_disk_projection

noncomputable section

open Set Metric
open scoped ContDiff NNReal

namespace Cartan.BindingSheetPolarDisk

open Folded SharpContinuation FoldedCenterPreparation
open FoldedBindingDisk (Rotation)
open BindingSheetDiskCoordinates BindingSheetOrbitChords BindingSheetDiskSamples
open CoreSlabOrbitCoordinates (append front append_front front_append append_sq)
open BindingLevelRayDifferential (meridianEmbedding)

private theorem block_eq (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (rad label : ℝ) (spin : Rotation) :
    append (key rad label spin) 0 + FoldedSlabSpectralDistance.place spin
      (BindingSheetMeridian.error param sectionMap height rad label) = block param sectionMap height rad label spin := by
  let time := BindingSheetRadiusHeight.logAt param rad
  let ray := parallelSlice (sectionSlice sectionMap) time label (height time label)
  let ref := BindingSheetFrameEstimates.reference label
  rw [append_key]
  change meridianEmbedding spin (rad • ref) + meridianEmbedding spin (rad • (ray-ref)) = rad • meridianEmbedding spin ray
  rw [← map_add, ← smul_add, add_sub_cancel, map_smul]

attribute [local irreducible] Folded.roundSection Folded.fittedRows BindingSheetMeridian.error
  parallelSlice Folded.sectionSlice

set_option maxHeartbeats 1200000 in
theorem polar_projection : Spec.folded_gate_binding_polar_disk_projection := by
  intro moving dim rows force large
  dsimp only
  intro tube caps buffer
  let param := SharpContinuation.parameter dim
  let sectionMap := Folded.roundSection moving rows
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  obtain ⟨collar, collarPos, collarSmall, estimates⟩ := BindingSheetSpectralGaps.collar positive tube caps buffer
  let width := collar/4
  have widthPos : 0 < width := by dsimp [width]; positivity
  have widthSmall : width < 1/4 := by dsimp [width]; linarith
  have margin : width < collar := by dsimp [width]; linarith
  refine ⟨width, widthPos, widthSmall, 1/2, ?_⟩
  rintro state ⟨map, height, sol, jet, imageEq⟩
  let field := BindingSheetMeridian.error param sectionMap height
  obtain ⟨gaps, angular, radial⟩ := estimates height sol.smoothHeight sol.continuousHeight sol.odd jet
  obtain ⟨offset, origin, onKeys, lipschitz⟩ := disk_error (width := collar) (field := field)
    (fun rad good label valid => (gaps rad good label valid).1)
    (fun _ first _ second _ valid _ other left right => orbit_chord (width := collar) (field := field)
      (fun rad good label ok => (gaps rad good label ok).2) angular radial first second valid other left right)
  let disk (matrix : Vec 5) := append matrix 0 + offset matrix
  let projection (matrix : Vec 5) := matrix + front (offset matrix)
  let vertical (matrix : Vec 5) := offset matrix 5
  have packed (matrix : Vec 5) : append (projection matrix) (vertical matrix) = disk matrix := by
    rw [← append_front (disk matrix)]
    congr 1
    · change matrix + front (offset matrix) = front (append matrix 0) + front (offset matrix)
      rw [front_append]
    · change offset matrix 5 = 0 + offset matrix 5; rw [zero_add]
  have zero : disk 0 = 0 := by
    change append 0 0 + offset 0 = 0
    rw [origin,add_zero]; ext index; fin_cases index <;> rfl
  have contained : closedBall (0 : Vec 5) width ⊆ ball 0 collar :=
    fun _ member => mem_ball.mpr ((mem_closedBall.mp member).trans_lt margin)
  have diskCont : ContinuousOn disk (closedBall 0 width) := by
    have iso : Isometry (fun matrix : Vec 5 => append matrix 0) := Isometry.of_dist_eq fun _ _ => append_dist ..
    exact iso.continuous.continuousOn.add (lipschitz.continuousOn.mono contained)
  have reads (rad : ℝ) (good : rad ∈ Ioc 0 width) (label : ℝ) (valid : label ∈ SharpContinuation.labels) (spin : Rotation) :
      disk (key rad label spin) = block param sectionMap height rad label spin := by
    change append (key rad label spin) 0 + offset (key rad label spin) = _
    rw [onKeys _ ⟨good.1, good.2.trans_lt margin⟩ _ valid spin]
    exact block_eq param sectionMap height rad label spin
  have size (matrix : Vec 5) (inDisk : matrix ∈ closedBall 0 width) : ‖disk matrix‖ = ‖matrix‖ := by
    by_cases nz : matrix = 0
    · simp [nz, zero]
    obtain ⟨label,valid,spin,repr⟩ := FoldedSlabSpectralDistance.presentation nz
    change matrix = key ‖matrix‖ label spin at repr
    have rad : ‖matrix‖ ∈ Ioc 0 width := ⟨norm_pos_iff.mpr nz, mem_closedBall_zero_iff.mp inDisk⟩
    have eqn := reads _ rad _ valid spin
    rw [← repr] at eqn
    rw [eqn]; exact block_norm tube (fun band => (caps band).1) buffer height rad.1.le valid spin
  refine ⟨projection, vertical, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [projection, origin, zero_add]; rfl
  · simp only [vertical, origin]; rfl
  · apply LipschitzOnWith.of_dist_le_mul
    intro first hFirst second hSecond
    simpa only [projection, add_sub_cancel_left] using ((block_bounds (offset first) (offset second)).1.trans
      (lipschitz.dist_le_mul _ (contained hFirst) _ (contained hSecond)))
  · apply LipschitzOnWith.of_dist_le_mul
    intro first hFirst second hSecond
    exact (block_bounds (offset first) (offset second)).2.trans (lipschitz.dist_le_mul _ (contained hFirst) _ (contained hSecond))
  · intro matrix member
    rw [← append_sq, packed, size _ member]
  · intro matrix value inside axis unit
    have small : ‖append matrix value‖ < width := (sq_lt_sq₀ (norm_nonneg _) widthPos.le).mp (by rwa [append_sq])
    change FoldedBindingScalarReadout.capPoint axis (append matrix value) ∈ Round.inSpace _ ↔ _
    rw [← imageEq, BindingSheetDiskCoverage.covers positive tube caps buffer sol (by linarith only [widthSmall]) zero diskCont reads small unit]
    constructor
    · rintro ⟨other, valid, eqn⟩
      rw [← packed] at eqn
      exact ⟨other,valid,by simpa only [front_append] using congrArg front eqn,
        congrArg (fun point : Vec 6 => point 5) eqn⟩
    · rintro ⟨other, valid, left, right⟩
      exact ⟨other,valid,by rw [← packed,left,right]⟩

end Cartan.BindingSheetPolarDisk
