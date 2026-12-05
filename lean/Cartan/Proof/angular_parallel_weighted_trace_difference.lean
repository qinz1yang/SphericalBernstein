import Cartan.Spec.angular_parallel_weighted_trace_difference
import Cartan.Lib.AngularTubeParallelEntries
import Cartan.Lib.AngularTraceCoefficientLimit

noncomputable section

open Cartan.AngularCylinder Cartan.AngularCylinder.AngularTube

namespace Cartan.Proof

theorem angular_parallel_weighted_trace_difference : Cartan.Spec.angular_parallel_weighted_trace_difference := by
  intro dim tube drift base curvatures hb hradius hp hpositive
  let square := 1 + tube.normalSpeed base ^ 2
  have hsquare : square ≠ 0 := by dsimp [square]; positivity
  have hcos (height : ℝ) (hh : |height| < tube.radius) : 0 < Real.cos height :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp (lt_of_lt_of_le hh hradius))
  have hsin (height : ℝ) (hh : |height| < tube.radius) :
      Real.sin height = Real.tan height * Real.cos height := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (hcos height hh).ne']
  have hstretch (height : ℝ) (hh : |height| < tube.radius) (i : Fin dim) :
      AngularTube.stretch (curvatures i) height = Real.cos height * (1 - curvatures i * Real.tan height) := by
    rw [AngularTube.stretch, hsin height hh]; ring
  have htrace (height : ℝ) (hh : |height| < tube.radius) :
      tube.traceAt drift base height = fderiv ℝ tube.normalSpeed base (1, 0) / square +
        drift base.1 * tube.normalSpeed base + ∑ i,
          ((Real.sin height + curvatures i * Real.cos height) / AngularTube.stretch (curvatures i) height -
            tube.labelShift base curvatures height i * tube.speedAxis base i / square) := by
    rw [tube.traceAt_principal hb hh hp (fun i => by
      rw [hstretch height hh i]; exact mul_ne_zero (hcos height hh).ne' (hpositive height hh i).ne') drift]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, square]
    ring
  have hdiff (height : ℝ) (hh : |height| < tube.radius) : tube.traceAt drift base height =
      tube.traceAt drift base 0 + height * tube.traceCoefficient base curvatures height := by
    by_cases hz : height = 0
    · simp [hz]
    have hzero : |(0 : ℝ)| < tube.radius := by simpa using tube.radius_pos
    rw [htrace height hh, htrace 0 hzero, AngularTube.traceCoefficient, ← mul_assoc]
    rw [show height * tanRatio height = Real.tan height by simp [tanRatio, hz]; field_simp]
    have hcenter (curvature : ℝ) : AngularTube.stretch curvature 0 = 1 := by simp [AngularTube.stretch]
    simp only [Real.sin_zero, Real.cos_zero, mul_one, zero_add, hcenter, sub_zero,
      div_one, labelShift, zero_div, zero_mul]
    conv_rhs => rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hd := (hpositive height hh i).ne'
    have hc := (hcos height hh).ne'
    change (_ / AngularTube.stretch (curvatures i) height - (_ - _ / AngularTube.stretch (curvatures i) height * _) *
      tube.speedAxis base i / square) = (_ - _ * tube.speedAxis base i / square) +
      Real.tan height * ((1 + curvatures i ^ 2 + tube.speedAxis base i ^ 2 / square) /
        (1 - curvatures i * Real.tan height))
    rw [hstretch height hh i, hsin height hh]
    have hinv := mul_inv_cancel₀ (show 1 - Real.tan height * curvatures i ≠ 0 by
      simpa [mul_comm] using hd)
    field_simp [hc, hd, hsquare] <;> ring_nf <;> linear_combination curvatures i * square * hinv
  exact ⟨hdiff, traceDifference_limit_of_identity tube base curvatures drift hdiff⟩

end Cartan.Proof
