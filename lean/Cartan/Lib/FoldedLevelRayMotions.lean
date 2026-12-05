import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.EquatorMeridianStabilizer

noncomputable section

namespace Cartan.FoldedLevelRayMotions

open AngularCylinder FoldedSharpLevelCoordinates
open scoped InnerProductSpace Matrix.Norms.Frobenius

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def rotate (rotation : Rotation) : Vec 6 →ₗᵢ[ℝ] Vec 6 := Polar.actLinearIsometry (dim := 0) rotation 1

def insert : Vec 3 →ₗᵢ[ℝ] Vec 6 where
  toLinearMap := BindingCayleyColumns.insertMeridian.toLinearMap
  norm_map' vec := by
    have eqn := BindingCayleyColumns.inner_insert vec vec
    simp only [real_inner_self_eq_norm_sq] at eqn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eqn

def mirror : Vec 3 →ₗᵢ[ℝ] Vec 3 where
  toLinearMap := FoldedOrbitGapReflection.mirror.toLinearMap
  norm_map' := FoldedOrbitGapReflection.mirror_norm

def signedMap (negative : Bool) : Vec 3 →ₗᵢ[ℝ] Vec 3 := if negative then mirror else LinearIsometry.id

def place (rotation : Rotation) (negative : Bool) :=
  (rotate rotation).comp (insert.comp (signedMap negative))

def polarity (negative : Bool) : ℝ := if negative then -1 else 1

theorem polarity_abs (negative : Bool) : |polarity negative| = 1 := by cases negative <;> simp [polarity]

theorem rotate_mul (first second : Rotation) (vec : Vec 6) :
    rotate first (rotate second vec) = rotate (first * second) vec := by
  simpa [rotate, Polar.actLinearIsometry] using Polar.act_act (dim := 0) first second 1 1 vec

theorem rotate_one (vec : Vec 6) : rotate 1 vec = vec := PhysicalSectionRealization.action_identity (dim := 0) vec

theorem orbit_as_rotate (sectionMap : Field (Vec 4)) (rotation : Rotation) (logq label amplitude : ℝ) :
    orbitRay sectionMap rotation logq label amplitude =
      rotate rotation (insert (parallelSlice (Folded.sectionSlice sectionMap) logq label amplitude)) := by
  ext idx
  fin_cases idx <;> rfl

theorem rotate_orbit (first second : Rotation) (sectionMap : Field (Vec 4)) (logq label amplitude : ℝ) :
    rotate first (orbitRay sectionMap second logq label amplitude) =
      orbitRay sectionMap (first * second) logq label amplitude := by
  simp only [orbit_as_rotate, rotate_mul]

theorem signed_orbit (data : MovingData) (rows : Folded.BandRows) (rotation : Rotation) (negative : Bool)
    (logq label amplitude : ℝ) :
    orbitRay (Folded.roundSection data rows) rotation logq (polarity negative * label) (polarity negative * amplitude) =
      place rotation negative (parallelSlice (Folded.sectionSlice (Folded.roundSection data rows)) logq label amplitude) := by
  rw [orbit_as_rotate]
  cases negative <;> simp [place, polarity, signedMap, FoldedEndpointSignedGraph.parallel_reflect, mirror]

open EquatorMeridianStabilizer

theorem rotate_mask (pole : Fin 3) (vec : Vec 6) : rotate (turnMotion pole) vec = masked (dim := 0) pole vec := by
  have eqn : (1 : Matrix.orthogonalGroup (Fin 0) ℝ) = axialMotion 0 := by
    apply Subtype.ext
    ext row
    exact Fin.elim0 row
  change act (turnMotion pole) 1 vec = _
  rw [eqn, motion_eq_masked]

theorem multiplier_zero (pole : Fin 3) (slot : Fin 6) : multiplier 0 pole slot = blockSigns pole slot := by
  have eqn : Fin.natAdd 0 slot = slot := Fin.ext (Nat.zero_add _)
  exact (congrArg (multiplier 0 pole) eqn).symm.trans (Fin.addCases_right ..)

theorem turn_insert (pole : Fin 3) (vec : Vec 3) : rotate (turnMotion pole) (insert vec) = insert vec := by
  rw [rotate_mask]
  ext idx
  change multiplier 0 pole idx * insert vec idx = insert vec idx
  rw [multiplier_zero]
  fin_cases idx <;> simp [blockSigns, insert, BindingCayleyColumns.insertMeridian]

abbrev axis (idx : Fin 6) : Vec 6 := EuclideanSpace.single idx 1

theorem turn_axis {pole : Fin 3} {idx : Fin 6} (negSign : blockSigns pole idx = -1) :
    rotate (turnMotion pole) (axis idx) = -axis idx := by
  rw [rotate_mask]
  ext slot
  change multiplier 0 pole slot * (axis idx) slot = -(axis idx) slot
  rw [multiplier_zero]
  by_cases same : slot = idx <;> simp [axis, PiLp.single_apply, same, negSign]

theorem insert_zero {idx : Fin 6} (hi : idx = 2 ∨ idx = 3 ∨ idx = 4) (vec : Vec 3) : insert vec idx = 0 := by
  rcases hi with rfl | rfl | rfl <;> rfl

end Cartan.FoldedLevelRayMotions
