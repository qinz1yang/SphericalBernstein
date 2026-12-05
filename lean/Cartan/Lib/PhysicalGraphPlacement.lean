import Cartan.Lib.FoldedGraphTargets
import Cartan.Lib.FoldedOrbitSymmetries
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Cartan.PhysicalGraphPlacement

def meridian {dim : ℕ} (axis : Vec dim) (unit : ‖axis‖ = 1) : Vec 4 →ₗᵢ[ℝ] Vec (dim+6) where
  toFun := Folded.meridianPoint axis
  map_add' first second := by
    unfold Folded.meridianPoint
    rw [← (coordinates dim).symm.map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact add_smul _ _ _
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change frame _ = frame _ + frame _
        rw [← map_add]; congr 1; ext index; fin_cases index <;> simp
      · rfl
  map_smul' scale point := by
    unfold Folded.meridianPoint
    rw [RingHom.id_apply, ← (coordinates dim).symm.map_smul]
    congr 1
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact mul_smul _ _ _
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change frame _ = scale • frame _
        rw [← map_smul]; congr 1; ext index; fin_cases index <;> simp
      · rfl
  norm_map' point := by
    change ‖Folded.meridianPoint axis point‖ = _
    simpa only [FoldedOrbitSymmetries.act_identity] using FoldedGraphTargets.target_norm 1 axis unit point

def place {dim : ℕ} (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (axis : Vec dim) (unit : ‖axis‖ = 1) : Vec 4 →ₗᵢ[ℝ] Vec (dim+6) :=
  (Polar.actLinearIsometry rotation 1).comp (meridian axis unit)

end Cartan.PhysicalGraphPlacement
