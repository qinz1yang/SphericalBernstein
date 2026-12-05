import Cartan.Lib.CoreSlabMeridianRates

noncomputable section

namespace Cartan.SlabRayIncrementAlgebra

open CoreSlabMeridianRates FoldedChamberHessianFiber

def value (points : Field (Vec 3)) (param time label angle common : ℝ) :=
  let sl := measureSlice points param time label
  let gradZ := (dataAt points param time label).gradient
  common - slideAt points param time label angle * gradZ /
      (stretchAt points param time label angle 0 * (1 + sl.speed ^ 2)) +
    ∑ idx : Fin 4, (Real.sin angle + sl.curv idx * Real.cos angle) / stretchAt points param time label angle idx

theorem increment {points : Field (Vec 3)} {param time label angle : ℝ} (common : ℝ)
    (small : |angle| ≤ 1/2^23) (budget : (dataAt points param time label).WithinBudget) :
    value points param time label angle common = value points param time label 0 common +
      angle * tubeLevel points param ![time,label,angle,0,0,0] := by
  by_cases zero : angle = 0
  · simp [zero]
  let sl := measureSlice points param time label
  let gradZ := (dataAt points param time label).gradient
  let square := 1 + sl.speed ^ 2
  have sqNe : square ≠ 0 := by dsimp [square]; positivity
  have cosPos : 0 < Real.cos angle := Real.cos_pos_of_mem_Ioo (abs_lt.mp (small.trans_lt (by linarith [Real.pi_gt_three] : (1/2^23:ℝ) < Real.pi/2)))
  have sine : Real.sin angle = Real.tan angle * Real.cos angle := by rw [Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ cosPos.ne']
  have scale (idx : Fin 4) : stretchAt points param time label angle idx =
      Real.cos angle * (1 - sl.curv idx * Real.tan angle) := by unfold stretchAt; rw [sine]; ring
  have st (idx : Fin 4) : stretchAt points param time label angle idx ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (half_stretch budget small idx)).ne'
  have denom (idx : Fin 4) : 1 - sl.curv idx * Real.tan angle ≠ 0 :=
    right_ne_zero_of_mul ((scale idx) ▸ st idx)
  let changeTerm := fun idx : Fin 4 => (1 + sl.curv idx ^ 2) / (1 - sl.curv idx * Real.tan angle)
  have angular (idx : Fin 4) : (Real.sin angle + sl.curv idx * Real.cos angle) / stretchAt points param time label angle idx =
      sl.curv idx + Real.tan angle * changeTerm idx := by
    rw [scale,sine]; dsimp [changeTerm]
    set curvature := sl.curv idx
    set tangent := Real.tan angle
    have den : 1 - curvature * tangent ≠ 0 := denom idx
    rw [div_eq_iff (mul_ne_zero cosPos.ne' den)]
    calc
      _ = (curvature * (1 - curvature * tangent) + tangent * (1 + curvature ^ 2)) * Real.cos angle := by ring
      _ = _ := by field_simp [den] <;> ring
  have shift : -(slideAt points param time label angle * gradZ /
      (stretchAt points param time label angle 0 * square)) =
      -(sl.drift * sl.length * gradZ / square) + Real.tan angle *
      (gradZ ^ 2 / (square * (1 - sl.curv 0 * Real.tan angle))) := by
    change -(((stretchAt points param time label angle 0 * sl.drift * sl.length - Real.sin angle * gradZ) * gradZ) / _) = _
    rw [scale,sine]; field_simp [sqNe,cosPos.ne',denom 0]; ring
  change value points param time label angle common = value points param time label 0 common +
    angle * ((if angle = 0 then 1 else Real.tan angle / angle) *
      ((∑ idx, changeTerm idx) + gradZ ^ 2 / (square * (1 - sl.curv 0 * Real.tan angle))))
  rw [if_neg zero,← mul_assoc,show angle * (Real.tan angle / angle) = Real.tan angle by field_simp]
  change common - _ + (∑ idx : Fin 4, (Real.sin angle + sl.curv idx * Real.cos angle) / stretchAt points param time label angle idx) = _
  rw [sub_eq_add_neg,shift]
  simp only [angular,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [value,slideAt,stretchAt,Real.cos_zero,Real.sin_zero,mul_zero,sub_zero,zero_mul,
    one_mul,zero_add,mul_one,div_one]
  change _ = common - sl.drift * sl.length * gradZ / square + (∑ idx, sl.curv idx) + _
  ring

end Cartan.SlabRayIncrementAlgebra
