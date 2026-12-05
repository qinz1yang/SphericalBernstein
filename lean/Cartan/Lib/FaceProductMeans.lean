import Cartan.Lib.FacePowerMeans

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FaceProductMeans

open FacePowerMeans

def mean (radial angular : Axis) (field : ℝ × ℝ → ℝ) :=
  radial.avg (fun time => angular.avg (fun angle => field (time, angle)))

theorem mean_eq (radial angular : Axis) (field : ℝ × ℝ → ℝ) :
    mean radial angular field = radial.factor * angular.factor *
      squareIntegral (fun time angle => (radial.weight time * angular.weight angle) * field (time, angle)) := by
  unfold mean Axis.avg squareIntegral
  simp_rw [mul_assoc (radial.weight _) (angular.weight _), intervalIntegral.integral_const_mul]
  simp_rw [mul_left_comm (radial.weight _) angular.factor, intervalIntegral.integral_const_mul]
  ring

theorem mean_swap (radial angular : Axis) {field : ℝ × ℝ → ℝ} (hf : Continuous field) :
    mean radial angular field = mean angular radial (fun pair => field pair.swap) := by
  rw [mean_eq, mean_eq, mul_comm radial.factor angular.factor]
  congr 1
  let weighted : Field ℝ := fun time angle => (radial.weight time * angular.weight angle) * field (time, angle)
  have hw : Continuous weighted.uncurry :=
    ((radial.weight_continuous.comp continuous_fst).mul (angular.weight_continuous.comp continuous_snd)).mul hf
  have hint : IntegrableOn weighted.uncurry (uIoc 0 1 ×ˢ uIoc 0 1) := by
    rw [uIoc_of_le zero_le_one]
    exact (hw.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [squareIntegral, weighted, Prod.swap_prod_mk, mul_comm (angular.weight _) (radial.weight _)] using
    intervalIntegral_intervalIntegral_swap hint

def radial (dim row : ℕ) : Axis := if row = 0 then ⟨false, 4⟩ else
  if row + 1 = 512 then ⟨true, dim - 1⟩ else ⟨false, 0⟩

def angular (col : ℕ) : Axis := if col + 1 = 128 then ⟨true, 1⟩ else ⟨false, 0⟩

theorem weight_eq {dim : ℕ} (cell : Cell (.physical dim)) (time angle : ℝ) :
    cell.weight time angle = (radial dim cell.row).weight time * (angular cell.col).weight angle := by
  by_cases first : cell.row.val = 0 <;> by_cases last : cell.row.val + 1 = 512 <;>
    by_cases endCol : cell.col.val + 1 = 128 <;>
    simp [Cell.weight, radial, angular, Mesh.rows, Mesh.cols, first, last, endCol, Axis.weight] at *
    <;> simp_all

theorem cell_weight_integral {dim : ℕ} (cell : Cell (.physical dim)) :
    squareIntegral cell.weight = (radial dim cell.row).mass * (angular cell.col).mass := by
  unfold squareIntegral
  simp_rw [weight_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    Axis.integral_weight]

theorem cell_average_eq {dim : ℕ} (cell : Cell (.physical dim)) (field : Field ℝ) :
    cell.average field = mean (radial dim cell.row) (angular cell.col) field.uncurry := by
  rw [Cell.average, cell_weight_integral, mean_eq]
  simp_rw [weight_eq]
  simp only [Axis.mass, div_eq_mul_inv, mul_inv_rev, inv_inv, Function.uncurry_apply_pair]
  ring

theorem variance_bound (radial angular : Axis) (field radialDeriv angularDeriv : ℝ × ℝ → ℝ)
    (hf : Continuous field) (hr : Continuous radialDeriv) (ha : Continuous angularDeriv)
    (radial_smooth : ∀ angle, ContDiff ℝ 1 (fun time => field (time, angle)))
    (angular_smooth : ∀ time, ContDiff ℝ 1 (fun angle => field (time, angle)))
    (deriv_r : ∀ time angle, deriv (fun arg => field (arg, angle)) time = radialDeriv (time, angle))
    (deriv_a : ∀ time angle, deriv (fun arg => field (time, arg)) angle = angularDeriv (time, angle)) :
    mean radial angular (fun pair => (field pair - mean radial angular field) ^ 2) ≤
      (mean radial angular (fun pair => radialDeriv pair ^ 2) +
       mean radial angular (fun pair => angularDeriv pair ^ 2)) / 2 := by
  let sectionMean (time : ℝ) := angular.avg (fun angle => field (time, angle))
  have hc : Continuous sectionMean := angular.average_param (field := fun time angle => field (time, angle)) hf
  let fluct (time angle : ℝ) := (field (time, angle) - sectionMean time) ^ 2
  let gap (pair : ℝ × ℝ) := (field pair - field (radial.anchor, pair.2)) ^ 2
  have hfluct : Continuous fluct.uncurry := (hf.sub (hc.comp continuous_fst)).pow 2
  have hgap : Continuous gap := (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).pow 2
  have split (time : ℝ) : angular.avg (fun angle => (field (time, angle) - mean radial angular field) ^ 2) =
      angular.avg (fluct time) + (sectionMean time - radial.avg sectionMean)^2 := by
    unfold fluct
    rw [angular.square_expansion (angular_smooth time).continuous,
      angular.square_expansion (angular_smooth time).continuous]
    change _ = _ - 2 * sectionMean time * sectionMean time + _ + _
    change angular.avg (fun angle => field (time, angle)^2) - 2 * radial.avg sectionMean * sectionMean time + (radial.avg sectionMean)^2 = _
    ring
  have conditional (time : ℝ) : angular.avg (fluct time) ≤
      (1/2 : ℝ) * angular.avg (fun angle => angularDeriv (time, angle)^2) := by
    have minimize := angular.mean_minimizes (angular_smooth time).continuous (field (time, angular.anchor))
    have anchor := angular.anchored (angular_smooth time)
    simp_rw [deriv_a] at anchor
    exact (minimize.trans anchor).trans_eq (by ring)
  have hasq : Continuous (fun pair : ℝ × ℝ => angularDeriv pair ^ 2) := by fun_prop
  have hrsq : Continuous (fun pair : ℝ × ℝ => radialDeriv pair ^ 2) := by fun_prop
  have fluct_le := radial.avg_le (second := fun time => (1/2 : ℝ) * angular.avg (fun angle => angularDeriv (time, angle)^2))
    (angular.average_param hfluct)
    (continuous_const.mul (angular.average_param (field := fun time angle => angularDeriv (time, angle)^2) hasq))
    (fun time _ => conditional time)
  have jensen (time : ℝ) : (sectionMean time - sectionMean radial.anchor)^2 ≤
      angular.avg (fun angle => gap (time, angle)) := by
    have bound := angular.le_square_avg (field := fun angle => field (time, angle) - field (radial.anchor, angle))
      ((angular_smooth time).continuous.sub (angular_smooth radial.anchor).continuous)
    rw [angular.avg_sub (angular_smooth time).continuous (angular_smooth radial.anchor).continuous] at bound
    exact bound
  have center_le : radial.avg (fun time => (sectionMean time - radial.avg sectionMean)^2) ≤
      mean radial angular gap :=
    (radial.mean_minimizes hc _).trans (radial.avg_le ((hc.sub continuous_const).pow 2)
      (angular.average_param (field := fun time angle => gap (time, angle)) hgap) (fun time _ => jensen time))
  rw [mean_swap radial angular hgap] at center_le
  have further (angle : ℝ) : radial.avg (fun time => gap (time, angle)) ≤
      (1/2 : ℝ) * radial.avg (fun time => radialDeriv (time, angle)^2) := by
    have anchor := radial.anchored (radial_smooth angle)
    simp_rw [deriv_r] at anchor
    exact anchor.trans_eq (by ring)
  have radial_le := angular.avg_le (second := fun angle => (1/2 : ℝ) * radial.avg (fun time => radialDeriv (time, angle)^2))
    (radial.average_param (field := fun angle time => gap (time, angle))
      (hgap.comp continuous_swap)) (continuous_const.mul (radial.average_param
      (field := fun angle time => radialDeriv (time, angle)^2) (hrsq.comp continuous_swap)))
    (fun angle _ => further angle)
  change radial.avg (fun time => angular.avg (fun angle => (field (time, angle) - _) ^ 2)) ≤ _
  simp_rw [split]
  rw [radial.avg_add (second := fun time => (sectionMean time - radial.avg sectionMean)^2)
    (angular.average_param hfluct) ((hc.sub continuous_const).pow 2)]
  rw [radial.avg_const_mul] at fluct_le
  rw [angular.avg_const_mul] at radial_le
  rw [mean_swap radial angular hrsq]
  have radial_total := center_le.trans radial_le
  change _ ≤ (1/2 : ℝ) * mean angular radial (fun pair => radialDeriv pair.swap ^ 2) at radial_total
  change _ ≤ (1/2 : ℝ) * mean radial angular (fun pair => angularDeriv pair ^ 2) at fluct_le
  linarith

end Cartan.FaceProductMeans
