import Cartan.Spec.cartan_normal_sign_forces_scalar_equator
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator.Axial
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator.Matrix
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator.Scalar

open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.Proof

theorem cartan_normal_sign_forces_scalar_equator : Cartan.Spec.cartan_normal_sign_forces_scalar_equator := by
  intro dim hdim normal nonzero signed
  let blocks := coordinates dim normal
  have blockSign (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) :
      let image : Blocks dim := WithLp.toLp 2
        (WithLp.toLp 2 (orthogonal.val.mulVec blocks.fst.ofLp),
          WithLp.toLp 2 (conjugate rotation blocks.snd.fst, blocks.snd.snd))
      image = blocks ∨ image = -blocks := by
    rcases signed rotation orthogonal with hpos | hneg
    · left
      simpa only [act, LinearIsometryEquiv.apply_symm_apply] using congrArg (coordinates dim) hpos
    · right
      simpa only [act, LinearIsometryEquiv.apply_symm_apply, map_neg] using congrArg (coordinates dim) hneg
  have hfront : blocks.fst = 0 := by
    apply NormalEquator.axial_eq_zero hdim
    intro orthogonal
    exact (blockSign 1 orthogonal).imp (congrArg (fun block : Blocks dim => block.fst))
      (congrArg (fun block : Blocks dim => block.fst))
  have hmatrix : blocks.snd.fst = 0 := by
    apply NormalEquator.matrix_eq_zero
    intro rotation
    exact (blockSign rotation 1).imp (congrArg (fun block : Blocks dim => block.snd.fst.val))
      (congrArg (fun block : Blocks dim => block.snd.fst.val))
  have hscalar : blocks.snd.snd ≠ 0 := by
    intro hzero
    apply nonzero
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [NormalEquator.inner_scalar normal normal hfront hmatrix]
    change blocks.snd.snd * blocks.snd.snd = 0
    rw [hzero, mul_zero]
  ext point
  change inner ℝ normal point.val = 0 ↔ (coordinates dim point.val).snd.snd = 0
  rw [NormalEquator.inner_scalar normal point.val hfront hmatrix]
  exact mul_eq_zero.trans (or_iff_left hscalar)

end Cartan.Proof
