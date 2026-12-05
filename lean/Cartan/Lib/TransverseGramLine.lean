import Cartan.Lib.AngularFrameArea

noncomputable section

open Matrix Cartan.Round
open scoped InnerProductSpace Matrix

namespace Cartan.TransverseGramLine

variable {dim amb : ℕ}

def frame (linear : Vec dim × ℝ →L[ℝ] Vec amb) (slope : Fin dim → ℝ) :=
  fun index => linear (axis index, slope index)

theorem frame_independent {linear : Vec dim × ℝ →L[ℝ] Vec amb} (hinj : Function.Injective linear)
    (slope : Fin dim → ℝ) : LinearIndependent ℝ (frame linear slope) := by
  apply Fintype.linearIndependent_iff.mpr
  intro weight relation index
  have hzero : (∑ idx, weight idx • (axis idx, slope idx)) = (0 : Vec dim × ℝ) := by
    apply hinj
    simpa only [map_sum, map_smul, map_zero, frame] using relation
  have projected := congrArg (fun pair : Vec dim × ℝ => pair.1 index) hzero
  simpa [Prod.fst_sum, axis, Pi.single_apply] using projected

theorem det_line {linear : Vec dim × ℝ →L[ℝ] Vec amb} (hinj : Function.Injective linear)
    (slope direction : Vec dim) (hne : direction ≠ 0) :
    ∃ constant mixed leading : ℝ, 0 < leading ∧
      ∀ time : ℝ, (gram ℝ (frame linear (slope + time • direction))).det =
        constant + mixed * time + leading * time ^ 2 := by
  classical
  let vertical := linear (0, 1)
  have hv : vertical ≠ 0 := by
    intro hz
    have hp := hinj (show linear (0, 1) = linear 0 by simpa using hz)
    simpa using congrArg Prod.snd hp
  let scale := ‖vertical‖
  have hs : 0 < scale := norm_pos_iff.mpr hv
  let unit := scale⁻¹ • vertical
  have unit_norm : ‖unit‖ = 1 := by simp [unit, norm_smul, scale, hv]
  have unit_inner : ⟪unit, unit⟫_ℝ = 1 := by simp [unit_norm]
  let shift := fun idx : Fin dim => ⟪linear (axis idx, 0), unit⟫_ℝ
  let offset := fun idx : Fin dim => -(shift idx * scale⁻¹)
  let perp := frame linear offset
  have split (idx : Fin dim) (height : ℝ) : linear (axis idx, height) =
      linear (axis idx, 0) + height • vertical := by
    rw [← map_smul, ← map_add]
    congr 1
    simp
  have perp_eq (idx : Fin dim) : perp idx = linear (axis idx, 0) - shift idx • unit := by
    change linear (axis idx, offset idx) = _
    rw [split]; simp [offset, unit, mul_smul, sub_eq_add_neg]
  have perp_inner (idx : Fin dim) : ⟪perp idx, unit⟫_ℝ = 0 := by
    rw [perp_eq, inner_sub_left, real_inner_smul_left, unit_inner, mul_one]
    exact sub_self _
  have inner_perp (idx : Fin dim) : ⟪unit, perp idx⟫_ℝ = 0 := (real_inner_comm ..).trans (perp_inner idx)
  let metric := gram ℝ perp
  have pos : metric.PosDef := Matrix.posDef_gram_of_linearIndependent (frame_independent hinj offset)
  let bias : Fin dim → ℝ := fun idx => shift idx + slope idx * scale
  let speed : Fin dim → ℝ := fun idx => direction idx * scale
  have speed_ne : speed ≠ 0 := by
    intro hz
    apply hne
    ext idx
    have hi : direction idx * scale = 0 := congrFun hz idx
    simpa using (mul_eq_zero.mp hi).resolve_right hs.ne'
  have positive : 0 < speed ⬝ᵥ (metric⁻¹ *ᵥ speed) := by
    simpa using pos.inv.dotProduct_mulVec_pos speed_ne
  have changeFrame (time : ℝ) (idx : Fin dim) :
      frame linear (slope + time • direction) idx = perp idx + (bias + time • speed) idx • unit := by
    rw [frame, split, perp_eq]
    simp only [bias, speed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    dsimp only [unit]
    rw [smul_smul]
    congr 2
    field_simp [hs.ne']; ring
  have matrix_eq (time : ℝ) : gram ℝ (frame linear (slope + time • direction)) =
      metric + vecMulVec (bias + time • speed) (bias + time • speed) := by
    ext row col
    change ⟪frame linear (slope + time • direction) row, frame linear (slope + time • direction) col⟫_ℝ =
      ⟪perp row, perp col⟫_ℝ + (bias + time • speed) row * (bias + time • speed) col
    rw [changeFrame, changeFrame]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, perp_inner,
      inner_perp, unit_inner, mul_zero, mul_one, zero_add, add_zero]
    ring
  refine ⟨metric.det * (1 + bias ⬝ᵥ (metric⁻¹ *ᵥ bias)),
    metric.det * (bias ⬝ᵥ (metric⁻¹ *ᵥ speed) + speed ⬝ᵥ (metric⁻¹ *ᵥ bias)),
    metric.det * (speed ⬝ᵥ (metric⁻¹ *ᵥ speed)), mul_pos pos.det_pos positive, ?_⟩
  intro time
  rw [matrix_eq, Angular.det_add_vecMulVec (isUnit_iff_ne_zero.mpr pos.det_pos.ne')]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

end Cartan.TransverseGramLine
