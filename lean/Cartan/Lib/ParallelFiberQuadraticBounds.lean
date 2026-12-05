import Cartan.Lib.ParallelFiberScalars

noncomputable section

open scoped BigOperators

namespace Cartan.ParallelFiber

open PhysicalDistanceMassForms

variable {size : ℕ}

private theorem pair_bound (weights : Fin size → ℝ) (left right : Slope size) {bound : ℝ}
    (positive : 0 ≤ bound) (coeff : ∀ idx, |weights idx| ≤ bound) :
    |∑ idx, weights idx * left idx * right idx| ≤ bound * ‖left‖ * ‖right‖ := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun idx => |left idx|) (fun idx => |right idx|)
  simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)] at cs
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx, bound * (|left idx| * |right idx|) := by
      apply Finset.sum_le_sum; intro idx _
      rw [abs_mul, abs_mul, mul_assoc]; gcongr; exact coeff idx
    _ ≤ _ := by rw [← Finset.mul_sum, mul_assoc]; gcongr

theorem diagonal_weight_error (weights values : Fin size → ℝ) {delta multiplier : ℝ}
    (nonneg : 0 ≤ delta) (small : delta ≤ 1 / 1000) (values_pos : ∀ idx, 0 ≤ values idx)
    (coeff : ∀ idx, |weights idx - 1| ≤ delta) (factor : |multiplier - 1| ≤ 6 * delta) :
    |multiplier * (∑ idx, weights idx * values idx) - ∑ idx, values idx| ≤
      8 * delta * ∑ idx, values idx := by
  have hcoeff (idx) : |multiplier * weights idx - 1| ≤ 8 * delta := by
    have hw : |weights idx| ≤ 101 / 100 := by
      have := abs_le.mp (coeff idx); apply abs_le.mpr; constructor <;> linarith
    calc
      _ = |(multiplier - 1) * weights idx + (weights idx - 1)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 6 * delta * (101 / 100) + delta := by rw [abs_mul]; gcongr; exact coeff idx
      _ ≤ _ := by linarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro idx _
  rw [show multiplier * (weights idx * values idx) - values idx = (multiplier * weights idx - 1) * values idx by ring,
    abs_mul, abs_of_nonneg (values_pos idx)]
  exact mul_le_mul_of_nonneg_right (hcoeff idx) (values_pos idx)

theorem trace_term_error {delta radius density total trace : ℝ} (hd : 0 ≤ delta) (hr : 0 ≤ radius)
    (hf : |density - 1| ≤ 6 * delta) (hshift : |total + trace| ≤ delta * radius)
    (hs : |total| ≤ (1 / 100) * radius) (ht : |trace| ≤ (1 / 1000) * radius) :
    |density * total ^ 2 - trace ^ 2| ≤ delta * radius ^ 2 := by
  have total_sq : total ^ 2 ≤ ((1 / 100) * radius) ^ 2 := by rw [← sq_abs total]; gcongr
  have diff : |total - trace| ≤ (11 / 1000) * radius := by linarith only [abs_sub total trace, hs, ht]
  calc
    _ = |(density - 1) * total ^ 2 + (total + trace) * (total - trace)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 6 * delta * ((1 / 100) * radius)^2 + (delta * radius) * ((11 / 1000) * radius) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg total)]; gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hd (sq_nonneg radius)]

theorem slope_term_errors (weights speeds : Fin size → ℝ) (base trial : Slope size)
    {heightSpeed delta radius total multiplier tail : ℝ} (hd : 0 ≤ delta) (hsmall : delta ≤ 1 / 1000)
    (hr : 0 ≤ radius) (hb : ‖base‖ ≤ delta) (hz : ‖trial‖ ≤ radius) (hh : |heightSpeed| ≤ radius)
    (hc : ∀ idx, |weights idx| ≤ 101 / 100) (hv : ∀ idx, |speeds idx| ≤ (101 / 100) * radius)
    (hl : |total| ≤ (1 / 100) * radius) (hm : |multiplier| ≤ 101 / 100) (ht : |tail| ≤ 101 / 100) :
    let moving := moment weights speeds base.ofLp trial.ofLp
    let rest := correction weights speeds base.ofLp trial.ofLp heightSpeed
    |multiplier * (rest + 2 * total * moving)| ≤ 5 * delta * radius ^ 2 ∧
      |tail * moving ^ 2| ≤ delta * radius ^ 2 := by
  intro moving rest
  have hvw (idx) : |weights idx * speeds idx| ≤ (101 / 100)^2 * radius := by
    rw [abs_mul, pow_two, mul_assoc]; gcongr <;> first | exact hc idx | exact hv idx
  have termA := pair_bound weights base trial (by norm_num) hc
  have termB := pair_bound (fun idx => weights idx * speeds idx) base base (by positivity) hvw
  have termC := pair_bound (fun idx => weights idx * speeds idx) base trial (by positivity) hvw
  have hhsq : heightSpeed ^ 2 ≤ radius ^ 2 := by rw [← sq_abs heightSpeed]; gcongr
  have hsecond (idx) : |weights idx * (heightSpeed ^ 2 + 3 * speeds idx ^ 2)| ≤ 5 * radius ^ 2 := by
    have hvsq : speeds idx ^ 2 ≤ ((101 / 100) * radius)^2 := by rw [← sq_abs (speeds idx)]; gcongr; exact hv idx
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ heightSpeed ^ 2 + 3 * speeds idx ^ 2)]
    calc
      _ ≤ (101 / 100) * (radius ^ 2 + 3 * ((101 / 100) * radius)^2) := by gcongr; exact hc idx
      _ ≤ _ := by nlinarith only [sq_nonneg radius]
  have termD := pair_bound (fun idx => weights idx * (heightSpeed ^ 2 + 3 * speeds idx ^ 2)) base base (by positivity) hsecond
  have tiny : delta ^ 2 ≤ delta / 1000 := by nlinarith only [mul_le_mul_of_nonneg_left hsmall hd]
  have tinyR := mul_le_mul_of_nonneg_right tiny hr
  have tinyR2 := mul_le_mul_of_nonneg_right tiny (sq_nonneg radius)
  have moveBound : |moving| ≤ 2 * delta * radius := by
    have eqn : moving = (∑ idx, weights idx * base idx * trial idx) -
        ∑ idx, (weights idx * speeds idx) * base idx * base idx := by
      dsimp [moving, moment]; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro; intro; ring
    rw [eqn]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (101 / 100) * ‖base‖ * ‖trial‖ + ((101 / 100)^2 * radius) * ‖base‖ * ‖base‖ := add_le_add termA termB
      _ ≤ (101 / 100) * delta * radius + ((101 / 100)^2 * radius) * delta * delta := by gcongr
      _ ≤ _ := by nlinarith only [tinyR, mul_nonneg hd hr]
  have restBound : |rest| ≤ (9 / 2) * delta * radius^2 := by
    have eqn : rest = (∑ idx, (weights idx * (heightSpeed^2 + 3 * speeds idx^2)) * base idx * base idx) -
        4 * ∑ idx, (weights idx * speeds idx) * base idx * trial idx := by
      dsimp [rest, correction]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro; intro; ring
    rw [eqn]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (5 * radius^2) * ‖base‖ * ‖base‖ + 4 * (((101 / 100)^2 * radius) * ‖base‖ * ‖trial‖) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; gcongr
      _ ≤ (5 * radius^2) * delta * delta + 4 * (((101 / 100)^2 * radius) * delta * radius) := by gcongr
      _ ≤ _ := by nlinarith only [tinyR2, mul_nonneg hd (sq_nonneg radius)]
  constructor
  · calc
      _ ≤ |multiplier| * (|rest| + 2 * |total| * |moving|) := by
        rw [abs_mul]; gcongr; simpa [abs_mul] using abs_add_le rest (2 * total * moving)
      _ ≤ (101 / 100) * ((9 / 2) * delta * radius^2 + 2 * ((1 / 100) * radius) * (2 * delta * radius)) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hd (sq_nonneg radius)]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg moving)]
    have moveSq : moving ^ 2 ≤ (2 * delta * radius)^2 := by rw [← sq_abs moving]; gcongr
    calc
      _ ≤ (101 / 100) * (2 * delta * radius)^2 := by gcongr
      _ ≤ _ := by nlinarith only [tinyR2, mul_nonneg hd (sq_nonneg radius)]

end Cartan.ParallelFiber
