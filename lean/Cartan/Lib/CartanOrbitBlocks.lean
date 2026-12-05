import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Cartan.Polar

open Cartan.Round Matrix

theorem coordinates_reflection (dim : ℕ) (point : Space (dim + 6)) :
    coordinates dim (Cartan.reflection dim point) = WithLp.toLp 2
      ((coordinates dim point).fst, -(coordinates dim point).snd) := by
  let changeBlocks : Space 6 ≃ₗᵢ[ℝ] WithLp 2 (traceFree × ℝ) :=
    (split 5 1).trans (.withLpProdCongr 2 frame lastCoord)
  have splitReflected : split dim 6 (Cartan.reflection dim point) =
      WithLp.toLp 2 ((split dim 6 point).fst, -(split dim 6 point).snd) := by
    simp [Cartan.reflection]
  change WithLp.toLp 2 ((split dim 6 (Cartan.reflection dim point)).fst,
    changeBlocks (split dim 6 (Cartan.reflection dim point)).snd) =
    WithLp.toLp 2 ((split dim 6 point).fst, -changeBlocks (split dim 6 point).snd)
  rw [splitReflected]
  change WithLp.toLp 2 ((split dim 6 point).fst, changeBlocks (-(split dim 6 point).snd)) = _
  rw [map_neg]

theorem coordinates_act {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (point : Space (dim + 6)) :
    coordinates dim (Cartan.act rotation orthogonal point) = WithLp.toLp 2
      (WithLp.toLp 2 (orthogonal.val.mulVec (WithLp.ofLp (coordinates dim point).fst)),
        WithLp.toLp 2 (conjugate rotation (coordinates dim point).snd.fst,
          (coordinates dim point).snd.snd)) := by
  simp [Cartan.act]

theorem reflection_act {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (point : Space (dim + 6)) :
    Cartan.reflection dim (Cartan.act rotation orthogonal point) =
      Cartan.act rotation orthogonal (Cartan.reflection dim point) := by
  apply (coordinates dim).injective
  rw [coordinates_reflection, coordinates_act, coordinates_act, coordinates_reflection]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  apply WithLp.ofLp_injective
  apply Prod.ext
  swap
  · rfl
  apply Subtype.ext
  change -(rotation.val * (coordinates dim point).snd.fst.val * rotation.valᵀ) =
    rotation.val * (-(coordinates dim point).snd.fst.val) * rotation.valᵀ
  rw [Matrix.mul_neg, Matrix.neg_mul]

theorem act_act {dim : ℕ} (first second : specialOrthogonalGroup (Fin 3) ℝ)
    (outer inner : orthogonalGroup (Fin dim) ℝ) (point : Space (dim + 6)) :
    Cartan.act first outer (Cartan.act second inner point) =
      Cartan.act (first * second) (outer * inner) point := by
  apply (coordinates dim).injective
  rw [coordinates_act, coordinates_act, coordinates_act]
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change WithLp.toLp 2 (outer.val *ᵥ (inner.val *ᵥ (coordinates dim point).fst.ofLp)) =
      WithLp.toLp 2 ((outer.val * inner.val) *ᵥ (coordinates dim point).fst.ofLp)
    rw [Matrix.mulVec_mulVec]
  · apply WithLp.ofLp_injective
    apply Prod.ext
    swap
    · rfl
    apply Subtype.ext
    change first.val * (second.val * (coordinates dim point).snd.fst.val * second.valᵀ) * first.valᵀ =
      (first.val * second.val) * (coordinates dim point).snd.fst.val * (first.val * second.val)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end Cartan.Polar
