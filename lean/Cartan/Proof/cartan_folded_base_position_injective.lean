import Cartan.Spec.cartan_folded_base_position_injective
import Cartan.Lib.FoldedBasePositionCoordinates
import Cartan.Lib.FoldedBaseTurnDiscriminant

noncomputable section

namespace Cartan.Proof

open Set Real FoldedGraphDiagonal FoldedBasePositionCoordinates
open scoped Matrix.Norms.Frobenius

private theorem beta_from_axis {dim : ℕ} {first second : ℝ} {axis other : Vec dim}
    (left : first ∈ Icc 0 (π / 2)) (right : second ∈ Icc 0 (π / 2))
    (unit : ‖axis‖ = 1) (otherUnit : ‖other‖ = 1)
    (same : cos first • axis = cos second • other) : first = second := by
  have nonnegative {beta : ℝ} (member : beta ∈ Icc 0 (π / 2)) : 0 ≤ cos beta :=
    cos_nonneg_of_mem_Icc ⟨by linarith [member.1, pi_pos], member.2⟩
  have lengths := congrArg norm same
  simp only [norm_smul, unit, otherUnit, mul_one, Real.norm_eq_abs, abs_of_nonneg (nonnegative left),
    abs_of_nonneg (nonnegative right)] at lengths
  exact strictAntiOn_cos.injOn ⟨left.1, by linarith [left.2, pi_pos]⟩
    ⟨right.1, by linarith [right.2, pi_pos]⟩ lengths

private theorem label_from_height {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {beta label other : ℝ} (radius : sin beta ≠ 0) (left : label ∈ Icc (-(π / 6)) (π / 6))
    (right : other ∈ Icc (-(π / 6)) (π / 6)) (same : rawHeight center beta label = rawHeight center beta other) :
    label = other := by
  have positive := (bounds.2.2.1 (sin beta ^ 2) ⟨sq_nonneg _, sin_sq_le_one _⟩ 0 ⟨le_rfl, zero_le_one⟩).1
  have equalSines : sin (3 * label) = sin (3 * other) :=
    mul_left_cancel₀ (pow_ne_zero 3 radius) (mul_right_cancel₀ positive.ne' same)
  have triple_mem {angle : ℝ} (member : angle ∈ Icc (-(π / 6)) (π / 6)) :
      3 * angle ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [member.1], by linarith [member.2]⟩
  linarith only [strictMonoOn_sin.injOn (triple_mem left) (triple_mem right) equalSines]

theorem cartan_folded_base_position_injective : Cartan.Spec.cartan_folded_base_position_injective := by
  intro coverage dim center allowed bounds base samples first second equal
  have positiveDim : 0 < dim := by rcases allowed with rfl | rfl <;> decide
  obtain ⟨beta, hb, label, hl, rotation, axis, unit, source⟩ := coverage dim positiveDim first
  obtain ⟨otherBeta, hob, otherLabel, hol, otherRotation, otherAxis, otherUnit, otherSource⟩ :=
    coverage dim positiveDim second
  have left := samples beta hb label hl rotation axis unit first source
  have right := samples otherBeta hob otherLabel hol otherRotation otherAxis otherUnit second otherSource
  have blocks := congrArg (coordinates dim) (left.symm.trans ((congrArg Subtype.val equal).trans right))
  rw [position_blocks, position_blocks] at blocks
  have heights := congrArg (fun value : Blocks dim => value.snd.snd) blocks
  have sameHeight : rawHeight center beta label = rawHeight center otherBeta otherLabel :=
    sin_arctan_strictMono.injective heights
  have axes := congrArg (fun value : Blocks dim => value.fst) blocks
  change scale (rawHeight center beta label) • (cos beta • axis) =
    scale (rawHeight center otherBeta otherLabel) • (cos otherBeta • otherAxis) at axes
  rw [← sameHeight] at axes
  have sourceAxes := smul_right_injective (Vec dim) (scale_pos _).ne' axes
  have sameBeta := beta_from_axis hb hob unit otherUnit sourceAxes
  subst otherBeta
  have sourceMatrices : sin beta • conjugate rotation (circle label) =
      sin beta • conjugate otherRotation (circle otherLabel) := by
    by_cases binding : sin beta = 0
    · simp only [binding, zero_smul]
    · have sameLabel := label_from_height bounds binding hl hol sameHeight
      subst otherLabel
      have matrices := congrArg (fun value : Blocks dim => value.snd.fst) blocks
      have turnedMatrices := smul_right_injective traceFree
        (mul_ne_zero (scale_pos (rawHeight center beta label)).ne' binding) matrices
      have gap := (bounds.2.2.1 (sin beta ^ 2) ⟨sq_nonneg _, sin_sq_le_one _⟩
        (sin (3 * label) ^ 2) ⟨sq_nonneg _, sin_sq_le_one _⟩).2.1
      exact congrArg (sin beta • ·) (FoldedBaseTurnDiscriminant.recover_circle
        (label := label) (turn := turnValue center beta label) rotation otherRotation gap turnedMatrices)
  apply Subtype.ext
  rw [source, otherSource, source_blocks, source_blocks, sourceAxes, sourceMatrices]

end Cartan.Proof
