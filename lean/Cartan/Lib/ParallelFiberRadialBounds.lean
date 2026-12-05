import Cartan.Lib.ParallelFiberGateBounds

noncomputable section

open scoped BigOperators

namespace Cartan.ParallelFiber

open PhysicalDistanceMassForms

variable {size : ℕ} {curv : Fin size → ℝ}

theorem radial_density_bounds (dim_le : size ≤ 10) (potential : fiberPotential curv ≤ 4393)
    {height scale : ℝ} (scale_mem : scale ∈ Set.Icc 0 1) (height_le : |height| ≤ scale / 320000)
    {base : Slope size} (base_le : ‖base‖ ≤ scale / 1995) :
    let delta := scale / 1995
    let areaRoot := root curv (height, base)
    let prod := jac curv height
    (∀ idx, parallelFactor curv height idx ≠ 0) ∧
      (∀ idx, |weight curv height idx - 1| ≤ delta) ∧
      |prod * areaRoot - 1| ≤ 6 * delta ∧ |prod / areaRoot - 1| ≤ 6 * delta ∧
      |prod / areaRoot ^ 3| ≤ 101 / 100 := by
  intro delta areaRoot prod
  have hd : 0 ≤ delta := by dsimp [delta]; linarith [scale_mem.1]
  have hd1 : delta ≤ 1 / 1000 := by dsimp [delta]; linarith [scale_mem.2]
  have factor := factor_deviation potential height_le
  have weights (idx) : |weight curv height idx - 1| ≤ delta := by
    have hb := weight_deviation (by linarith [scale_mem.2] : scale / 4500 ≤ 1 / 1000) (factor idx)
    dsimp [weight, delta]; linarith only [hb, scale_mem.1]
  have jacBound : |prod - 1| ≤ 5 * delta := jac_deviation dim_le scale_mem factor
  have hprod := abs_le.mp jacBound
  have prodPos : 0 < prod := by linarith
  have slopeNonneg : 0 ≤ parallelSlopeSquare curv (height, base) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have slopeLe : parallelSlopeSquare curv (height, base) ≤ 101 / 100 * delta ^ 2 := by
    rw [slope_eq]
    calc
      _ ≤ ∑ idx, (101 / 100 : ℝ) * base idx ^ 2 := by
        gcongr with idx
        linarith [(abs_le.mp (weights idx)).2]
      _ = 101 / 100 * ‖base‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      _ ≤ _ := by gcongr
  have rootSq : areaRoot ^ 2 = 1 + parallelSlopeSquare curv (height, base) :=
    Real.sq_sqrt (by linarith)
  have rootNonneg : 0 ≤ areaRoot := Real.sqrt_nonneg _
  have rootOne : 1 ≤ areaRoot := by nlinarith only [rootSq, rootNonneg, slopeNonneg]
  have small : areaRoot - 1 ≤ delta / 10 := by
    nlinarith only [rootSq, slopeLe, sq_nonneg (areaRoot - 1), mul_le_mul_of_nonneg_right hd1 hd,
      mul_nonneg (sub_nonneg.mpr rootOne) (by linarith : 0 ≤ areaRoot - 1)]
  have hdprod : (prod - 1) * areaRoot ≥ -(5 * delta) * (101 / 100) ∧
      (prod - 1) * areaRoot ≤ 5 * delta * (101 / 100) := by
    have hb : |(prod - 1) * areaRoot| ≤ 5 * delta * (101 / 100) := by
      rw [abs_mul, abs_of_nonneg rootNonneg]; gcongr; linarith
    simpa [neg_mul] using abs_le.mp hb
  refine ⟨fun idx => ne_of_gt (by linarith [(abs_le.mp (factor idx)).1, scale_mem.2]), weights, ?_, ?_, ?_⟩
  · apply abs_le.mpr; constructor <;> nlinarith only [hdprod.1, hdprod.2, rootOne, small, hd]
  · rw [show prod / areaRoot - 1 = (prod - areaRoot) / areaRoot by field_simp [show areaRoot ≠ 0 by linarith],
      abs_div, abs_of_nonneg rootNonneg]
    apply (div_le_iff₀ (by linarith)).2
    have := mul_le_mul_of_nonneg_left rootOne (show 0 ≤ 6 * delta by positivity)
    apply abs_le.mpr; constructor <;> linarith
  · rw [abs_of_nonneg (by positivity : 0 ≤ prod / areaRoot ^ 3)]
    apply (div_le_iff₀ (by positivity : 0 < areaRoot ^ 3)).2
    have cube : (1 : ℝ) ^ 3 ≤ areaRoot ^ 3 := by gcongr
    linarith

theorem radial_curvature_bounds (dim_pos : 1 ≤ size) (potential : fiberPotential curv ≤ 4393)
    (trace_le : |fiberTrace curv| ≤ 1 / 10 ^ 8) {height scale : ℝ}
    (scale_mem : scale ∈ Set.Icc 0 1) (height_le : |height| ≤ scale / 320000) (speed : ℝ) :
    let length := Real.sqrt (fiberPotential curv)
    let amplitude := length * |speed|
    let speeds := fun idx => rate curv height idx * speed
    |speed| ≤ amplitude ∧ (∀ idx, |speeds idx| ≤ (101 / 100) * amplitude) ∧
      |(∑ idx, speeds idx) + fiberTrace curv * speed| ≤ (scale / 1995) * amplitude ∧
      |fiberTrace curv * speed| ≤ (1 / 1000) * amplitude := by
  intro length amplitude speeds
  have hp : 1 ≤ fiberPotential curv := by
    have hn : (1:ℝ) ≤ size := by exact_mod_cast dim_pos
    unfold fiberPotential
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun (idx : Fin size) _ => sq_nonneg (curv idx))]
  have hl2 : length ^ 2 = fiberPotential curv := Real.sq_sqrt (by linarith)
  have hln : 0 ≤ length := Real.sqrt_nonneg _
  have hl1 : 1 ≤ length := by nlinarith
  have hl67 : length ≤ 67 := by nlinarith
  have factor := factor_deviation potential height_le
  have cf (idx) : 999 / 1000 ≤ parallelFactor curv height idx := by linarith [(abs_le.mp (factor idx)).1, scale_mem.2]
  have cp (idx) : 0 < parallelFactor curv height idx := by linarith [cf idx]
  have per (idx : Fin size) : 1 + curv idx ^ 2 ≤ fiberPotential curv := by
    rw [potential_eq]; exact Finset.single_le_sum (f := fun idx => 1 + curv idx ^ 2)
      (fun idx _ => by positivity) (Finset.mem_univ idx)
  have hw (idx) : weight curv height idx ≤ 101 / 100 := by
    unfold weight; apply (div_le_iff₀ (sq_pos_of_pos (cp idx))).2
    have low : (999 / 1000 : ℝ)^2 ≤ parallelFactor curv height idx ^ 2 := by gcongr; exact cf idx
    linarith
  have hsamp : |speed| ≤ amplitude := by
    dsimp [amplitude]; simpa using mul_le_mul_of_nonneg_right hl1 (abs_nonneg speed)
  refine ⟨hsamp, ?_, ?_, ?_⟩
  · intro idx
    have rateLe : |rate curv height idx| ≤ 101 / 100 * length := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      have step : weight curv height idx * (1 + curv idx ^ 2) ≤ 101 / 100 * fiberPotential curv := by
        apply mul_le_mul (hw idx) (per idx) (by positivity) (by norm_num)
      nlinarith only [rate_identity curv (cp idx).ne', step, hp, hl2]
    dsimp [speeds, amplitude]; rw [abs_mul, ← mul_assoc]; gcongr
  · have term (idx : Fin size) : |rate curv height idx + curv idx| ≤
        (|height| * (1000 / 999)) * (1 + curv idx ^ 2) := by
      rw [rate_shift curv (cp idx).ne', abs_mul, abs_neg, abs_div, abs_of_pos (cp idx),
        abs_of_pos (by positivity : 0 < 1 + curv idx ^ 2)]
      gcongr
      apply (div_le_iff₀ (cp idx)).2
      calc
        |Real.sin height| ≤ |height| := Real.abs_sin_le_abs
        _ = |height| * (1000 / 999) * (999 / 1000) := by ring
        _ ≤ _ := by gcongr; exact cf idx
    have totalLe : |∑ idx, (rate curv height idx + curv idx)| ≤ (|height| * (1000 / 999)) * fiberPotential curv := by
      rw [potential_eq, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun idx _ => term idx))
    have ht : |height| * (1000 / 999) * length ≤ scale / 1995 := by
      calc
        _ ≤ (scale / 320000) * (1000 / 999) * 67 := by gcongr; linarith [scale_mem.1]
        _ ≤ _ := by linarith [scale_mem.1]
    have eid : (∑ idx, speeds idx) + fiberTrace curv * speed = (∑ idx, (rate curv height idx + curv idx)) * speed := by
      simp [speeds, fiberTrace, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    rw [eid, abs_mul]
    calc
      _ ≤ (|height| * (1000 / 999) * fiberPotential curv) * |speed| := by gcongr
      _ = (|height| * (1000 / 999) * length) * amplitude := by dsimp [amplitude]; rw [← hl2]; ring
      _ ≤ _ := by gcongr
  · rw [abs_mul]
    calc
      _ ≤ (1 / 10 ^ 8 : ℝ) * |speed| := by gcongr
      _ ≤ _ := by apply mul_le_mul (by norm_num) hsamp (abs_nonneg _) (by norm_num)

end Cartan.ParallelFiber
