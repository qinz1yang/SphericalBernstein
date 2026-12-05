import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

namespace Cartan.GatedPhysicalFiberBounds

open PhysicalDistanceMassForms

theorem factor_bounds {size : ℕ} {curv : Fin size → ℝ} {value : ℝ}
    (potential : fiberPotential curv ≤ 4393) (small : |value| ≤ 1 / 320000)
    (index : Fin size) : 0 < parallelFactor curv value index ∧ parallelFactor curv value index ≤ 2 := by
  have term : curv index ^ 2 ≤ ∑ slot, curv slot ^ 2 :=
    Finset.single_le_sum (fun slot _ => sq_nonneg (curv slot)) (Finset.mem_univ index)
  have curvature : |curv index| ≤ 67 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 67)).mp
    rw [sq_abs]
    unfold fiberPotential at potential
    linarith [Nat.cast_nonneg (α := ℝ) size]
  have correction : |curv index * Real.sin value| ≤ 67 * (1 / 320000 : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul curvature (Real.abs_sin_le_abs.trans small) (abs_nonneg _) (by norm_num)
  have valueSq : value ^ 2 ≤ 1 := by
    simpa using sq_le_sq' (a := value) (b := (1 : ℝ))
      (by linarith [(abs_le.mp small).1]) (by linarith [(abs_le.mp small).2])
  unfold parallelFactor
  constructor
  · linarith [Real.one_sub_sq_div_two_le_cos (x := value), (abs_le.mp correction).2]
  · linarith [Real.cos_le_one value, (abs_le.mp correction).1]

theorem gated_bounds {size : ℕ} {curv : Fin size → ℝ} {jet : Jet size}
    (potential : fiberPotential curv ≤ 4393) (small : |jet.1| ≤ 1 / 320000)
    (gated : gaugeSquare curv jet ≤ (1 / 2000 : ℝ) ^ 2) :
    0 ≤ areaRatio curv jet ∧ 0 ≤ gaugeSquare curv jet ∧ ‖jet.2‖ ^ 2 ≤ 4 := by
  have factors := factor_bounds potential small
  have slope : 0 ≤ parallelSlopeSquare curv jet := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have denom : 0 < 1 + parallelSlopeSquare curv jet := by linarith
  have ratio : parallelSlopeSquare curv jet / (1 + parallelSlopeSquare curv jet) ≤ (1 / 2000 : ℝ) ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans gated
  have slopeBound : parallelSlopeSquare curv jet ≤ 1 := by
    linarith [(div_le_iff₀ denom).mp ratio]
  refine ⟨mul_nonneg (Finset.prod_nonneg fun index _ => (factors index).1.le) (Real.sqrt_nonneg _),
    add_nonneg (div_nonneg slope denom.le) (sq_nonneg _), ?_⟩
  calc
    ‖jet.2‖ ^ 2 = ∑ index, (jet.2 index) ^ 2 := EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ index, 4 * (jet.2 index / parallelFactor curv jet.1 index) ^ 2 := by
      apply Finset.sum_le_sum
      intro index _
      let factor := parallelFactor curv jet.1 index
      have pos : 0 < factor := (factors index).1
      have bound : factor ^ 2 ≤ 4 := by
        exact ((sq_le_sq₀ pos.le (by norm_num : (0 : ℝ) ≤ 2)).mpr (factors index).2).trans (by norm_num)
      calc
        _ = factor ^ 2 * (jet.2 index / factor) ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    _ = 4 * parallelSlopeSquare curv jet := (Finset.mul_sum ..).symm
    _ ≤ 4 := by linarith

end Cartan.GatedPhysicalFiberBounds
