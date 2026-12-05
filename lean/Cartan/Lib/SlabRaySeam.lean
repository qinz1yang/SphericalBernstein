import Cartan.Lib.PhysicalFrameOrbitTransport
import Cartan.Lib.CoreSlabOrbitCoordinates

noncomputable section

namespace Cartan.SlabRaySeam

open FoldedCoreSlab CoreSlabOrbitCoordinates FoldedBindingMatrix BindingCayleyColumns
open scoped Matrix.Norms.Frobenius

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem reordered_frame : ∃ swap : Rotation, ∀ vec : Vec 3,
    conjugate swap (frame !₂[vec 0,-vec 1,0,0,0]) = -frame !₂[vec 0,vec 1,0,0,0] := by
  obtain ⟨swap, reorders⟩ := PhysicalFrameOrbitTransport.uniform_reorder
  refine ⟨swap, fun vec => ?_⟩
  let four : Vec 4 := !₂[vec 0,vec 1,0,vec 2]
  have same := congrArg (coordinates 0) (reorders (0 : Vec 0) four)
  rw [Polar.coordinates_reflection, Polar.coordinates_act] at same
  simp only [Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply] at same
  exact (congrArg (fun arg => arg.ofLp.2.ofLp.1) same).symm

private theorem reordered_insert : ∃ swap : Rotation, ∀ vec : Vec 3,
    rotate swap (insertMeridian (FoldedOrbitGapReflection.mirror vec)) = -insertMeridian vec := by
  obtain ⟨swap, matrixEq⟩ := reordered_frame
  refine ⟨swap, fun vec => ?_⟩
  rw [rotate_insert]
  change append (frame.symm (conjugate swap (frame !₂[vec 0,-vec 1,0,0,0]))) (-vec 2) = -insertMeridian vec
  rw [matrixEq, map_neg, LinearIsometryEquiv.symm_apply_apply]
  ext index
  fin_cases index <;> rfl

theorem signed_ray_reorder (data : MovingData) (rows : Folded.BandRows) (param : ℝ) :
    let sectionMap := Folded.roundSection data rows
    ∃ swap : Rotation, ∀ (time label angle : ℝ) (rot : Rotation),
      ray param sectionMap time (-label) (-angle) (rot * swap) =
        (timeAt param time,-(ray param sectionMap time label angle rot).2) := by
  intro sectionMap
  obtain ⟨swap, turned⟩ := reordered_insert
  refine ⟨swap, ?_⟩
  intro time label angle rot
  let points := Folded.sectionSlice sectionMap
  let value := parallelSlice points time label angle
  have sampleEq := sample_eq data rows param (rot*swap) true time label angle
  apply (show sample points param (rot*swap) true time label angle = ray param sectionMap time (-label) (-angle) (rot*swap)
    by simpa only [sign, ite_true, neg_one_mul] using sampleEq).symm.trans
  change (timeAt param time, rotate (rot*swap) (insertMeridian (FoldedOrbitGapReflection.mirror value))) =
    (timeAt param time,-rotate rot (insertMeridian value))
  rw [← rotate_product, turned, map_neg]

end Cartan.SlabRaySeam
