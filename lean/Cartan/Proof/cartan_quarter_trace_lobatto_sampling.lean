import Cartan.Spec.cartan_quarter_trace_lobatto_sampling
import Cartan.Lib.QuarterLobattoTransfer

namespace Cartan.Proof

open QuarterLobattoTransfer

theorem cartan_quarter_trace_lobatto_sampling : Cartan.Spec.cartan_quarter_trace_lobatto_sampling := by
  intro space _ _ _ curve bound sampleBound ellipse samples target member
  letI : InnerProductSpace ℝ space := InnerProductSpace.complexToReal
  letI : IsScalarTower ℝ ℂ space := IsScalarTower.restrictScalars ℝ ℂ space
  let point : ℝ := 1 - 8 * target
  have in_interval : point ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [point]
    constructor <;> linarith only [member.1, member.2]
  have at_target : (1 - (point : ℂ)) / 8 = (target : ℂ) := by
    simp [point] <;> ring
  have sampled := transfer (count := 128) (degree := 40) (sample := sampleBound)
    (ContinuousLinearMap.id ℝ space) (fun param : ℂ => curve ((1 - param) / 8))
    (by decide) (by decide) (by apply ContinuousLinearMap.norm_id_le) ellipse (by
      intro index
      simpa [angle, QuarterFrozenTrace.node] using samples index) in_interval
  let error : ℝ := 2 * bound / (8 ^ 40 * (8 - 1))
  let theta : ℝ := 40 * (Real.pi / (2 * 128))
  change ‖curve ((1 - (point : ℂ)) / 8)‖ ≤ (sampleBound + error) / Real.cos theta + error at sampled
  rw [at_target] at sampled
  have theta_nonneg : 0 ≤ theta := by dsimp [theta]; positivity
  have theta_le : theta ≤ 1 / 2 := by dsimp [theta]; linarith only [Real.pi_lt_d2]
  have cosine : 7 / 8 ≤ Real.cos theta := by
    linarith only [pow_le_pow_left₀ theta_nonneg theta_le 2,
      Real.one_sub_sq_div_two_le_cos (x := theta)]
  have bound_nonneg : 0 ≤ bound := ellipse.2.1
  have sample_nonneg : 0 ≤ sampleBound := (norm_nonneg _).trans (samples 0)
  have error_nonneg : 0 ≤ error := by dsimp [error]; positivity
  apply sampled.trans
  refine (add_le_add (div_le_div_of_nonneg_left (add_nonneg sample_nonneg error_nonneg)
    (by norm_num : (0 : ℝ) < 7 / 8) cosine) (le_refl error)).trans ?_
  dsimp [error]
  norm_num <;> linarith only [bound_nonneg]

end Cartan.Proof
