import Cartan.Spec.cartan_parallel_area_gated_fiber_estimates
import Cartan.Lib.ParallelFiberRadialBounds
import Cartan.Lib.ParallelFiberSecondVariation
import Cartan.Lib.ParallelFiberQuadraticBounds

noncomputable section

open scoped BigOperators

namespace Cartan.Proof

open PhysicalDistanceMassForms ParallelFiber

private theorem collect_fiber_errors {density slopeFactor tail total trace kinetic loss rest moving
    flatKinetic flatLoss delta : ℝ}
    (kinetic_error : |slopeFactor * kinetic - flatKinetic| ≤ 8 * delta * flatKinetic)
    (loss_error : |density * loss - flatLoss| ≤ 8 * delta * flatLoss)
    (trace_error : |density * total ^ 2 - trace ^ 2| ≤ delta * (flatKinetic + flatLoss))
    (mixed_error : |slopeFactor * (rest + 2 * total * moving)| ≤ 5 * delta * (flatKinetic + flatLoss))
    (tail_error : |tail * moving ^ 2| ≤ delta * (flatKinetic + flatLoss)) :
    |density * (total ^ 2 - loss) + slopeFactor * (kinetic + rest + 2 * total * moving) - tail * moving ^ 2 -
      (flatKinetic - flatLoss + trace ^ 2)| ≤ 15 * delta * (flatKinetic + flatLoss) := by
  rcases abs_le.mp kinetic_error with ⟨kl, ku⟩
  rcases abs_le.mp loss_error with ⟨ll, lu⟩
  rcases abs_le.mp trace_error with ⟨tl, tu⟩
  rcases abs_le.mp mixed_error with ⟨ml, mu⟩
  rcases abs_le.mp tail_error with ⟨al, au⟩
  apply abs_le.mpr
  constructor <;> linarith only [kl, ku, ll, lu, tl, tu, ml, mu, al, au]

private theorem radial_fiber_hessian {size : ℕ} (dim_pos : 1 ≤ size) (dim_le : size ≤ 10)
    {curv : Fin size → ℝ} (potential : fiberPotential curv ≤ 4393) (trace_le : |fiberTrace curv| ≤ 1 / 10 ^ 8)
    {jet : Jet size} (height_le : |jet.1| ≤ 1 / 320000) (slope_le : ‖jet.2‖ ≤ 1 / 1995)
    {scale : ℝ} (scale_mem : scale ∈ Set.Icc 0 1) (dir : Jet size) :
    |iteratedFDeriv ℝ 2 (areaRatio curv) (scale • jet) ![dir, dir] -
      (‖dir.2‖ ^ 2 - fiberPotential curv * dir.1 ^ 2)| ≤
    (15 * scale / 1995 + (fiberTrace curv) ^ 2 / fiberPotential curv) *
      (‖dir.2‖ ^ 2 + fiberPotential curv * dir.1 ^ 2) := by
  let point := scale • jet
  let delta := scale / 1995
  let weights := weight curv point.1
  let speeds := fun idx => rate curv point.1 idx * dir.1
  let total := ∑ idx, speeds idx
  let trace := fiberTrace curv * dir.1
  let amp := Real.sqrt (fiberPotential curv) * |dir.1|
  let energy := ‖dir.2‖ ^ 2 + fiberPotential curv * dir.1 ^ 2
  let radius := Real.sqrt energy
  let areaRoot := root curv point
  let prod := jac curv point.1
  let density := prod * areaRoot
  let slopeFactor := prod / areaRoot
  let tail := prod / areaRoot ^ 3
  let moving := moment weights speeds point.2.ofLp dir.2.ofLp
  let rest := correction weights speeds point.2.ofLp dir.2.ofLp dir.1
  let kinetic := ∑ idx, weights idx * dir.2 idx ^ 2
  let loss := ∑ idx, (dir.1 ^ 2 + speeds idx ^ 2)
  have scale_nn := scale_mem.1
  have hd : 0 ≤ delta := by dsimp [delta]; positivity
  have hd1 : delta ≤ 1 / 1000 := by dsimp [delta]; linarith [scale_mem.2]
  have hpoint : |point.1| ≤ scale / 320000 := by
    change |scale * jet.1| ≤ _; rw [abs_mul, abs_of_nonneg scale_nn]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left height_le scale_nn
  have hbase : ‖point.2‖ ≤ delta := by
    change ‖scale • jet.2‖ ≤ _; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg scale_nn]
    simpa [delta, div_eq_mul_inv] using mul_le_mul_of_nonneg_left slope_le scale_nn
  have hp : 0 < fiberPotential curv := by
    have hn : (1 : ℝ) ≤ size := by exact_mod_cast dim_pos
    unfold fiberPotential
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun (idx : Fin size) _ => sq_nonneg (curv idx))]
  have ha : 0 ≤ amp := by dsimp [amp]; positivity
  have hrad : 0 ≤ radius := Real.sqrt_nonneg _
  have hr2 : radius ^ 2 = energy := Real.sq_sqrt (by dsimp [energy]; positivity)
  have ha2 : amp ^ 2 = fiberPotential curv * dir.1 ^ 2 := by
    dsimp [amp]; rw [mul_pow, Real.sq_sqrt hp.le, sq_abs]
  have hra : amp ≤ radius := by
    apply (sq_le_sq₀ ha hrad).mp; rw [hr2, ha2]; dsimp [energy]; linarith [sq_nonneg ‖dir.2‖]
  have hrz : ‖dir.2‖ ≤ radius := by
    apply (sq_le_sq₀ (norm_nonneg _) hrad).mp; rw [hr2]; dsimp [energy]; linarith [mul_nonneg hp.le (sq_nonneg dir.1)]
  rcases radial_density_bounds dim_le potential scale_mem hpoint hbase with ⟨regular, weight_dev, dens_dev, slope_dev, tail_small⟩
  change |density - 1| ≤ 6 * delta at dens_dev
  change |slopeFactor - 1| ≤ 6 * delta at slope_dev
  rcases radial_curvature_bounds dim_pos potential trace_le scale_mem hpoint dir.1 with ⟨speed_le, speeds_le, shift_le, trace_small⟩
  have shiftR : |total + trace| ≤ delta * radius := shift_le.trans (mul_le_mul_of_nonneg_left hra hd)
  have traceR : |trace| ≤ (1 / 1000) * radius := trace_small.trans (mul_le_mul_of_nonneg_left hra (by norm_num))
  have totalR : |total| ≤ (1 / 100) * radius := by
    have ht : |total| ≤ |total + trace| + |trace| := by simpa using abs_sub (total + trace) trace
    linarith only [ht, shiftR, traceR, mul_le_mul_of_nonneg_right hd1 hrad, hrad]
  have weights_small (idx) : |weights idx| ≤ 101 / 100 := by
    have hh : |weights idx - 1| ≤ delta := weight_dev idx
    have := abs_le.mp hh; apply abs_le.mpr; constructor <;> linarith
  have slope_small : |slopeFactor| ≤ 101 / 100 := by
    have := abs_le.mp slope_dev; apply abs_le.mpr; constructor <;> linarith
  have terr := trace_term_error hd hrad dens_dev shiftR totalR traceR
  have serr := slope_term_errors weights speeds point.2 dir.2 hd hd1 hrad hbase hrz (speed_le.trans hra)
    weights_small (fun idx => (speeds_le idx).trans (mul_le_mul_of_nonneg_left hra (by norm_num))) totalR slope_small tail_small
  have kinetic_error : |slopeFactor * kinetic - ‖dir.2‖^2| ≤ 8 * delta * ‖dir.2‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact diagonal_weight_error weights _ hd hd1 (fun idx => sq_nonneg (dir.2 idx)) weight_dev slope_dev
  let terms := fun idx => (1 + curv idx ^ 2) * dir.1 ^ 2
  have sum_terms : ∑ idx, terms idx = fiberPotential curv * dir.1 ^ 2 := by
    rw [potential_eq, Finset.sum_mul]
  have sum_loss : loss = ∑ idx, weights idx * terms idx := by
    apply Finset.sum_congr rfl; intro idx _
    calc
      _ = (1 + rate curv point.1 idx ^ 2) * dir.1 ^ 2 := by dsimp [speeds]; ring
      _ = _ := by rw [rate_identity curv (regular idx)]; dsimp [weights, terms]; ring
  have loss_error : |density * loss - fiberPotential curv * dir.1^2| ≤ 8 * delta * (fiberPotential curv * dir.1^2) := by
    rw [sum_loss, ← sum_terms]
    exact diagonal_weight_error weights terms hd hd1 (fun idx => by dsimp [terms]; positivity) weight_dev dens_dev
  have formula : iteratedFDeriv ℝ 2 (areaRatio curv) point ![dir, dir] =
      density * (total ^ 2 - loss) + slopeFactor * (kinetic + rest + 2 * total * moving) - tail * moving ^ 2 :=
    hessian_formula curv point dir regular
  have slopes : |slopeFactor * (rest + 2 * total * moving)| ≤ 5 * delta * radius^2 ∧
      |tail * moving^2| ≤ delta * radius^2 := serr
  rw [hr2] at terr slopes
  have bound := collect_fiber_errors kinetic_error loss_error terr slopes.1 slopes.2
  have trace_budget : trace ^ 2 ≤ (fiberTrace curv ^ 2 / fiberPotential curv) * energy := by
    calc
      _ = (fiberTrace curv ^ 2 / fiberPotential curv) * (fiberPotential curv * dir.1 ^ 2) := by
        dsimp [trace]; field_simp [hp.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); dsimp [energy]; linarith [sq_nonneg ‖dir.2‖]
  rw [← formula] at bound
  change |iteratedFDeriv ℝ 2 (areaRatio curv) point ![dir, dir] - _| ≤ _
  calc
    _ = |(iteratedFDeriv ℝ 2 (areaRatio curv) point ![dir, dir] -
          (‖dir.2‖ ^ 2 - fiberPotential curv * dir.1^2 + trace^2)) + trace^2| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 15 * delta * energy + (fiberTrace curv ^ 2 / fiberPotential curv) * energy := by
      rw [abs_of_nonneg (sq_nonneg trace)]; exact add_le_add bound trace_budget
    _ = _ := by dsimp [energy, delta]; ring

theorem cartan_parallel_area_gated_fiber_estimates : Cartan.Spec.cartan_parallel_area_gated_fiber_estimates := by
  intro size dimension curv potential trace jet height gate
  have dim_le : size ≤ 10 := by omega
  rcases gate_controls dim_le potential height gate with ⟨slope, area⟩
  exact ⟨fun _ scale_mem dir => radial_fiber_hessian (by omega) dim_le potential trace height slope scale_mem dir, area⟩

end Cartan.Proof
