import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.PolarSectionBlocks
import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open Set NormedSpace
open scoped InnerProductSpace

namespace Cartan.EquatorMeridianSectionCalculus

open Round Polar Polar.Latitude EquatorChamber

variable {dim : ℕ} [NeZero dim]

def axialIndex (dim : ℕ) [NeZero dim] : Fin (dim + 6) := Fin.castAdd 6 (0 : Fin dim)

def matrixIndex (dim : ℕ) (pos : Fin 6) : Fin (dim + 6) := Fin.natAdd dim pos

theorem block_indices_ne {left right : ℕ} (first : Fin left) (second : Fin right) :
    Fin.castAdd right first ≠ Fin.natAdd left second := by
  intro he
  have hval := congrArg Fin.val he
  change first.val = left + second.val at hval
  omega

def sectionCombination (dim : ℕ) [NeZero dim] (axial first second : ℝ) : Vec (dim + 6) :=
  axial • axis (axialIndex dim) + first • axis (matrixIndex dim 0) + second • axis (matrixIndex dim 1)

theorem meridianPoint_eq (dim : ℕ) [NeZero dim] (beta angle : ℝ) :
    meridianPoint dim beta angle = sectionCombination dim (Real.cos beta)
      (Real.sin beta * Real.cos angle) (Real.sin beta * Real.sin angle) := by
  apply PiLp.ext
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun pos => ?_) (fun pos => ?_) index
  · by_cases hz : pos = 0
    · subst pos
      simp [meridianPoint, sectionPoint, sectionCombination, axialIndex, matrixIndex, axis,
        PiLp.single_apply, join, appendReal, sourceSection, block_indices_ne]
    · have hv : pos.val ≠ 0 := fun h => hz (Fin.ext (h.trans (Fin.val_zero _).symm))
      simp [meridianPoint, sectionPoint, sectionCombination, axialIndex, matrixIndex, axis,
        PiLp.single_apply, join, appendReal, sourceSection, hz, hv, block_indices_ne]
  · fin_cases pos <;> simp [meridianPoint, sectionPoint, sectionCombination, axialIndex, matrixIndex,
      axis, PiLp.single_apply, join, appendReal, sourceSection, Ne.symm (block_indices_ne _ _)]

theorem meridianPoint_mem (dim : ℕ) [NeZero dim] (beta angle : ℝ) :
    meridianPoint dim beta angle ∈ inSpace (equator dim) := by
  apply mem_base.mpr
  constructor
  · unfold meridianPoint
    rw [norm_sectionPoint (Nat.pos_of_ne_zero (NeZero.ne dim))]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [appendReal, sourceSection, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    linear_combination Real.sin beta ^ 2 * Real.sin_sq_add_cos_sq angle + Real.sin_sq_add_cos_sq beta
  · rw [← scalar_block, meridianPoint, sectionPoint_height_block]
    rfl

theorem radialTangent (dim : ℕ) [NeZero dim] (beta angle : ℝ) :
    HasDerivAt (fun t => meridianPoint dim t angle)
      (sectionCombination dim (-Real.sin beta) (Real.cos beta * Real.cos angle)
        (Real.cos beta * Real.sin angle)) beta := by
  simp only [meridianPoint_eq, sectionCombination]
  exact (((Real.hasDerivAt_cos beta).smul_const _).add
    (((Real.hasDerivAt_sin beta).mul_const _).smul_const _)).add
    (((Real.hasDerivAt_sin beta).mul_const _).smul_const _)

theorem angularTangent (dim : ℕ) [NeZero dim] (beta angle : ℝ) :
    HasDerivAt (meridianPoint dim beta)
      (sectionCombination dim 0 (Real.sin beta * -Real.sin angle)
        (Real.sin beta * Real.cos angle)) angle := by
  change HasDerivAt (fun t => meridianPoint dim beta t) _ _
  simp only [meridianPoint_eq, sectionCombination, zero_smul, zero_add]
  simpa only [Pi.add_def, zero_add] using (((hasDerivAt_const angle (Real.cos beta • axis (axialIndex dim))).add
    (((Real.hasDerivAt_cos angle).const_mul (Real.sin beta)).smul_const (axis (matrixIndex dim 0)))).add
    (((Real.hasDerivAt_sin angle).const_mul (Real.sin beta)).smul_const (axis (matrixIndex dim 1))))

theorem dual_norm_sq {size : ℕ} (functional : Vec size →L[ℝ] ℝ) :
    ‖functional‖ ^ 2 = ∑ index, (functional (axis index)) ^ 2 := by
  let vec := (InnerProductSpace.toDual ℝ (Vec size)).symm functional
  have hcoord (index : Fin size) : functional (axis index) = vec index := by
    calc
      _ = ⟪vec, axis index⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
      _ = _ := by rw [axis, EuclideanSpace.inner_single_right]; simp
  rw [← (InnerProductSpace.toDual ℝ (Vec size)).symm.norm_map functional, EuclideanSpace.real_norm_sq_eq]
  simp [hcoord, vec, Real.norm_eq_abs]

theorem polar_squares (beta angle axial first second : ℝ)
    (hrad : Real.cos beta * axial + Real.sin beta * Real.cos angle * first +
      Real.sin beta * Real.sin angle * second = 0) :
    Real.sin beta ^ 2 * (axial ^ 2 + first ^ 2 + second ^ 2) =
    Real.sin beta ^ 2 * ((-Real.sin beta) * axial + Real.cos beta * Real.cos angle * first +
      Real.cos beta * Real.sin angle * second) ^ 2 +
    (Real.sin beta * -Real.sin angle * first + Real.sin beta * Real.cos angle * second) ^ 2 := by
  let along := Real.cos angle * first + Real.sin angle * second
  let across := -Real.sin angle * first + Real.cos angle * second
  have hrot : along ^ 2 + across ^ 2 = first ^ 2 + second ^ 2 := by
    dsimp [along, across]
    linear_combination (first ^ 2 + second ^ 2) * Real.sin_sq_add_cos_sq angle
  have htan : axial ^ 2 + along ^ 2 = (-Real.sin beta * axial + Real.cos beta * along) ^ 2 := by
    have hz : Real.cos beta * axial + Real.sin beta * along = 0 := by dsimp [along]; linarith only [hrad]
    have hid : (Real.cos beta * axial + Real.sin beta * along)^2 +
        (-Real.sin beta * axial + Real.cos beta * along)^2 = axial ^ 2 + along ^ 2 := by
      linear_combination (axial ^ 2 + along ^ 2) * Real.sin_sq_add_cos_sq beta
    simpa [hz] using hid.symm
  calc
    _ = Real.sin beta ^ 2 * ((axial ^ 2 + along ^ 2) + across ^ 2) := by linarith only [congrArg (Real.sin beta ^ 2 * ·) hrot]
    _ = _ := by rw [htan]; dsimp [along, across]; ring

end Cartan.EquatorMeridianSectionCalculus
