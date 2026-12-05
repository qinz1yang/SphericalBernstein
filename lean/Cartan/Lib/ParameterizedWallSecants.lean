import Mathlib

noncomputable section

namespace Cartan.ParameterizedWallSecants

open Filter Topology

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

def quotient (field : Base × ℝ → ℝ) (edge atEdge : ℝ) (point : Base × ℝ) : ℝ :=
  if point.2 = edge then atEdge else (field point - field (point.1,edge)) / (point.2 - edge)

theorem continuous_at_wall {field : Base × ℝ → ℝ} {center : Base} {wall : ℝ}
    (smooth : ContDiffAt ℝ 1 field (center,wall)) :
    ContinuousAt (quotient field wall (fderiv ℝ field (center,wall) (0,1))) (center,wall) := by
  let origin := (center,wall)
  let linear := fderiv ℝ field origin
  let slope := linear (0,1)
  change Tendsto (quotient field wall slope) (𝓝 origin) (𝓝 (quotient field wall slope (center,wall)))
  rw [show quotient field wall slope (center,wall) = slope by simp [quotient]]
  apply Metric.tendsto_nhds.mpr
  intro eps positive
  have approx := (hasStrictFDerivAt_iff_isLittleO.mp (smooth.hasStrictFDerivAt one_ne_zero)).bound (half_pos positive)
  have pull : ContinuousAt (fun point : Base × ℝ => (point,(point.1,wall))) origin := by fun_prop
  filter_upwards [pull.tendsto approx] with point bound
  rw [Real.dist_eq]
  by_cases equal : point.2 = wall
  · simpa only [quotient, equal, ite_true, sub_self, abs_zero] using positive
  · let offset := point.2 - wall
    have vec : point - (point.1,wall) = offset • ((0,1) : Base × ℝ) := by ext <;> simp [offset]
    have len : ‖point - (point.1,wall)‖ = |offset| := by rw [vec, norm_smul]; simp [Prod.norm_def]
    change ‖field point - field (point.1,wall) - linear (point - (point.1,wall))‖ ≤ eps / 2 * ‖point - (point.1,wall)‖ at bound
    rw [len, vec, map_smul, smul_eq_mul, Real.norm_eq_abs] at bound
    have hz : offset ≠ 0 := sub_ne_zero.mpr equal
    rw [quotient, if_neg equal]
    change |(field point - field (point.1,wall)) / offset - slope| < eps
    rw [div_sub' hz, abs_div]
    apply lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr hz)).mpr ?_) (half_lt_self positive)
    exact bound

end Cartan.ParameterizedWallSecants
