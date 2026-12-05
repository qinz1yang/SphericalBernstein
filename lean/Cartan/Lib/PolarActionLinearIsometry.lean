import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Cartan.Polar

def actLinearIsometry {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : Matrix.orthogonalGroup (Fin dim) ℝ) : Vec (dim + 6) →ₗᵢ[ℝ] Vec (dim + 6) where
  toFun := act rotation orthogonal
  map_add' first second := by
    unfold act
    rw [(coordinates dim).map_add, ← (coordinates dim).symm.map_add]
    apply congrArg (coordinates dim).symm
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change WithLp.toLp 2 (orthogonal.val.mulVec
        ((coordinates dim first).fst.ofLp + (coordinates dim second).fst.ofLp)) = _
      rw [Matrix.mulVec_add]
      rfl
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply Subtype.ext
        change rotation.val * ((coordinates dim first).snd.fst.val +
          (coordinates dim second).snd.fst.val) * rotation.valᵀ = _
        rw [mul_add, add_mul]
        rfl
      · rfl
  map_smul' scale point := by
    unfold act
    rw [(coordinates dim).map_smul, ← (coordinates dim).symm.map_smul]
    apply congrArg (coordinates dim).symm
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change WithLp.toLp 2 (orthogonal.val.mulVec (scale • (coordinates dim point).fst.ofLp)) = _
      rw [Matrix.mulVec_smul]
      rfl
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply Subtype.ext
        change rotation.val * (scale • (coordinates dim point).snd.fst.val) * rotation.valᵀ = _
        rw [mul_smul_comm, smul_mul_assoc]
        rfl
      · rfl
  norm_map' := norm_polar_act rotation orthogonal

end Cartan.Polar
