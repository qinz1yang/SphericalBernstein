import Mathlib
import Cartan.Defs

noncomputable section

open MeasureTheory Set

namespace Cartan.BoundedCellAverages

abbrev domain := (Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)

def algebra : Subalgebra ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {field | ContinuousOn field domain ∧ ∃ bound : ℝ, ∀ point ∈ domain, |field point| ≤ bound}
  algebraMap_mem' scalar := ⟨continuousOn_const, |scalar|, fun _ _ => le_rfl⟩
  add_mem' := by
    rintro first second ⟨hc, bound, hb⟩ ⟨hd, cap, he⟩
    refine ⟨hc.add hd, bound + cap, fun point hp => ?_⟩
    exact (abs_add_le ..).trans (add_le_add (hb point hp) (he point hp))
  mul_mem' := by
    rintro first second ⟨hc, bound, hb⟩ ⟨hd, cap, he⟩
    refine ⟨hc.mul hd, bound * cap, fun point hp => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hb point hp) (he point hp) (abs_nonneg _) ((abs_nonneg _).trans (hb point hp))

abbrev Observable := ↥algebra

def ofContinuous (field : ℝ × ℝ → ℝ) (cont : Continuous field) : Observable := by
  refine ⟨field, cont.continuousOn, ?_⟩
  obtain ⟨bound, hb⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1) |>.prod
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).exists_bound_of_continuousOn cont.continuousOn
  exact ⟨bound, fun point hp => hb point ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩⟩

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

abbrev squareMeasure := unitMeasure.prod unitMeasure

theorem ae_domain : ∀ᵐ point ∂squareMeasure, point ∈ domain := by
  simp only [squareMeasure, unitMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

theorem integrable (field : Observable) : Integrable field.val squareMeasure := by
  obtain ⟨hc, bound, hb⟩ := field.property
  apply Integrable.of_bound (C := bound)
  · simp only [squareMeasure, unitMeasure, Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  · exact ae_domain.mono fun point hp => hb point hp

theorem integral_eq_square (field : Observable) :
    (∫ point, field.val point ∂squareMeasure) = squareIntegral (fun time angle => field.val (time, angle)) := by
  rw [integral_prod field.val (integrable field)]
  simp only [squareIntegral, unitMeasure, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

def integral : Observable →ₗ[ℝ] ℝ where
  toFun field := ∫ point, field.val point ∂squareMeasure
  map_add' first second := integral_add (integrable first) (integrable second)
  map_smul' scalar field := integral_const_mul scalar field.val

theorem weight_cont (cell : Cell .cylinder) : Continuous cell.weight.uncurry := by
  change Continuous (fun point : ℝ × ℝ => (1 : ℝ) * (if cell.col.val + 1 = Mesh.cylinder.cols then 1 - point.2 else 1))
  by_cases focal : cell.col.val + 1 = Mesh.cylinder.cols <;>
    simp [focal] <;> fun_prop

def weight (cell : Cell .cylinder) : Observable := ofContinuous _ (weight_cont cell)

theorem weight_on (cell : Cell .cylinder) : ∀ point ∈ domain, 0 ≤ (weight cell).val point := by
  rintro ⟨time, angle⟩ ⟨_, hang⟩
  change 0 ≤ cell.weight time angle
  simp [Cell.weight]
  split <;> linarith [hang.2]

theorem square_weight (cell : Cell .cylinder) :
    squareIntegral cell.weight = if cell.col.val + 1 = 56 then 1/2 else 1 := by
  by_cases focal : cell.col.val + 1 = 56
  · simp [squareIntegral, Cell.weight, Mesh.cols, focal]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun point : ℝ => point)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _), integral_id]
    norm_num
  · simp [squareIntegral, Cell.weight, Mesh.cols, focal]

theorem weight_pos (cell : Cell .cylinder) : 0 < squareIntegral cell.weight := by
  rw [square_weight]
  split <;> norm_num

def mean (cell : Cell .cylinder) : Observable →ₗ[ℝ] ℝ where
  toFun field := integral (weight cell * field) / squareIntegral cell.weight
  map_add' first second := by rw [mul_add, map_add, add_div]
  map_smul' scalar field := by rw [mul_smul_comm, map_smul]; simp [mul_div_assoc]

theorem mean_eq (cell : Cell .cylinder) (field : Observable) :
    mean cell field = cell.average (fun time angle => field.val (time, angle)) := by
  change (∫ point, (weight cell * field).val point ∂squareMeasure) / _ = _
  rw [integral_eq_square]
  rfl

theorem mean_nonneg (cell : Cell .cylinder) {field : Observable} (h : ∀ point ∈ domain, 0 ≤ field.val point) :
    0 ≤ mean cell field := by
  apply div_nonneg _ (weight_pos cell).le
  apply integral_nonneg_of_ae
  exact ae_domain.mono fun point hp => mul_nonneg (weight_on cell point hp) (h point hp)

theorem mean_mono (cell : Cell .cylinder) {first second : Observable}
    (h : ∀ point ∈ domain, first.val point ≤ second.val point) : mean cell first ≤ mean cell second := by
  have step := mean_nonneg cell (field := second - first) fun point hp => sub_nonneg.mpr (h point hp)
  rwa [map_sub, sub_nonneg] at step

@[simp] theorem mean_one (cell : Cell .cylinder) : mean cell 1 = 1 := by
  rw [mean_eq]
  simp [Cell.average, (weight_pos cell).ne']

abbrev constant (value : ℝ) : Observable := algebraMap ℝ Observable value

@[simp] theorem mean_constant (cell : Cell .cylinder) (value : ℝ) : mean cell (constant value) = value := by
  rw [constant, Algebra.algebraMap_eq_smul_one, map_smul, mean_one, smul_eq_mul, mul_one]

theorem cauchy_sq (cell : Cell .cylinder) (first second : Observable) :
    (mean cell (first * second)) ^ 2 ≤ mean cell (first ^ 2) * mean cell (second ^ 2) := by
  set inner := mean cell (first * second)
  set left := mean cell (first ^ 2)
  set right := mean cell (second ^ 2)
  have polynomial (scalar : ℝ) : 0 ≤ scalar ^ 2 * left + 2 * scalar * inner + right := by
    have step := mean_nonneg cell (field := (constant scalar * first + second) ^ 2)
      fun point _ => sq_nonneg _
    have eqn : (constant scalar * first + second) ^ 2 =
        scalar ^ 2 • first ^ 2 + (2 * scalar) • (first * second) + second ^ 2 := by
      simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat]; ring
    simpa only [eqn, map_add, map_smul, smul_eq_mul] using step
  have disc := discrim_le_zero (a := left) (b := 2 * inner) (c := right)
    (fun scalar => by linarith [polynomial scalar])
  unfold discrim at disc
  nlinarith

end Cartan.BoundedCellAverages
