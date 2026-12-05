import Cartan.Lib.PhysicalMeridianMatrixBounds
import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open Matrix

namespace Cartan.PhysicalParallelGramLaw

def tiltedMetric (factor slope : Coords 2) : SqMat 2 :=
  diagonal (fun index => factor index ^ 2) + vecMulVec slope slope

def slopeSquare (factor slope : Coords 2) : ℝ := ∑ index, (slope index / factor index) ^ 2

theorem tilted_laws (factor slope : Coords 2) (pos : ∀ index, 0 < factor index) :
    (tiltedMetric factor slope).det = (∏ index, factor index) ^ 2 * (1 + slopeSquare factor slope) ∧
    quadratic (tiltedMetric factor slope)⁻¹ slope = slopeSquare factor slope / (1 + slopeSquare factor slope) := by
  have nz0 := (pos 0).ne'
  have nz1 := (pos 1).ne'
  have det_eq : (tiltedMetric factor slope).det = (∏ index, factor index) ^ 2 * (1 + slopeSquare factor slope) := by
    simp [tiltedMetric, Matrix.det_fin_two, Matrix.vecMulVec,
      Fin.prod_univ_two, slopeSquare, Fin.sum_univ_two]
    field_simp
    ring
  refine ⟨det_eq, ?_⟩
  have symm : tiltedMetric factor slope 1 0 = tiltedMetric factor slope 0 1 := by
    simp [tiltedMetric, Matrix.vecMulVec, mul_comm]
  rw [PhysicalMeridianMatrixBounds.inv_eval symm, det_eq, div_mul_eq_div_div]
  congr 1
  simp [PhysicalMeridianMatrixBounds.energy, tiltedMetric, Matrix.vecMulVec,
    Fin.prod_univ_two, slopeSquare, Fin.sum_univ_two]
  field_simp
  ring

open PhysicalDistanceMassForms

theorem short_factor_pos {size : ℕ} {curv : Coords size} {height : ℝ}
    (bound : fiberPotential curv ≤ 4393) (short : |height| ≤ 1 / 100000) (index : Fin size) :
    0 < parallelFactor curv height index := by
  have small := Finset.single_le_sum (f := fun entry => curv entry ^ 2)
    (fun entry _ => sq_nonneg (curv entry)) (Finset.mem_univ index)
  have sum_bound : ∑ entry, curv entry ^ 2 ≤ 4393 := by
    unfold fiberPotential at bound
    linarith only [bound, Nat.cast_nonneg (α := ℝ) size]
  have abs_bound : |curv index| ≤ 67 := by nlinarith [small.trans sum_bound, sq_abs (curv index)]
  have trig := mul_le_mul abs_bound (Real.abs_sin_le_abs.trans short) (abs_nonneg (Real.sin height))
    (by norm_num : (0 : ℝ) ≤ 67)
  have height_sq : height ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr short
  rw [← abs_mul] at trig
  unfold parallelFactor
  linarith [Real.one_sub_sq_div_two_le_cos (x := height), le_abs_self (curv index * Real.sin height)]

end Cartan.PhysicalParallelGramLaw
