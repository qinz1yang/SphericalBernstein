import Cartan.Lib.UnitCellCoefficientRegularity
import Cartan.Lib.CylinderCellPullback

noncomputable section

open Set

namespace Cartan.AdjustedCellCoefficients

open UnitCellCoefficientRegularity CylinderCellPullback CylinderMassTransport

private theorem angularInterior (cell : Cell .cylinder) {angle : ℝ} (inside : angle ∈ Ioo 0 1) :
    gridZ cell.col angle ∈ Ioo 0 (Real.pi / 6) := by
  have colBound : cell.col.val ≤ 55 := Nat.le_of_lt_succ (show cell.col.val < 56 from cell.col.isLt)
  have realBound : (cell.col.val : ℝ) ≤ 55 := by exact_mod_cast colBound
  have endpoint : stepZ * 56 = Real.pi / 6 := by unfold stepZ CylinderWindowFlux.angularWidth; ring
  constructor
  · exact mul_pos stepZ_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) inside.1)
  · rw [← endpoint]
    exact mul_lt_mul_of_pos_left (by linarith [inside.2]) stepZ_pos

private theorem regularVariableRadial {field : ℝ × ℝ → Form}
    (fixed : ∀ velocity value, Regular (fun point => (field point).eval velocity value))
    {radial : ℝ × ℝ → ℝ} (regRadial : Regular radial) (angular value : ℝ) :
    Regular (fun point => (field point).eval ![radial point, angular] value) := by
  have base := fixed ![0, angular] value
  have atOne := fixed ![1, angular] value
  have leading := fixed ![1, 0] 0
  apply ((base.add (regRadial.mul ((atOne.sub base).sub leading))).add
    ((regRadial.mul regRadial).mul leading)).congr
  intro point _
  simp only [CylinderTailSquare.eval_pair]
  ring

theorem regularTransportedEval {moving : MovingData} {param ref shift : ℝ} (upper : ℝ)
    (nonnegParam : 0 ≤ param) (nonnegRef : 0 ≤ ref)
    (control : MovingWindowForms.coefficientControl moving param shift)
    (cell : Cell .cylinder) (velocity : Coords 2) (value : ℝ) :
    Regular (fun point =>
      let radial := gridX upper cell.row point.1
      (shiftedForm moving param shift radial (gridZ cell.col point.2)).eval
        ![timeRate param radial * (velocity 0 / width upper - transport param ref radial * value),
          velocity 1 / stepZ] value) := by
  let location := Function.uncurry (site upper cell)
  let field := fun point => shiftedForm moving param shift (location point).1 (location point).2
  have contSite : Continuous location := site_continuous upper cell
  have fixed (speed : Coords 2) (height : ℝ) : Regular (fun point => (field point).eval speed height) := by
    refine ⟨(control.1 speed height).comp contSite.continuousOn (fun point inside =>
      ⟨mem_univ _, angularInterior cell inside.2⟩), ?_⟩
    obtain ⟨bound, _, boundOn⟩ := control.2
    exact ⟨bound * (speed 0 ^ 2 + speed 1 ^ 2 + height ^ 2), fun time angle inside =>
      boundOn _ _ (angularInterior cell inside.2) speed height⟩
  have contRate := (CylinderTailWeight.rate_continuous param).comp contSite.fst
  have contTransport := (transport_continuous nonnegParam nonnegRef).comp contSite.fst
  exact regularVariableRadial fixed (Regular.of_continuous (contRate.mul
    (continuous_const.sub (contTransport.mul continuous_const)))) (velocity 1 / stepZ) value

end Cartan.AdjustedCellCoefficients
