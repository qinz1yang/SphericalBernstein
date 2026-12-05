import Cartan.Spec.folded_sharp_fitted_distance_cayley_bounds
import Cartan.Lib.CayleyHeightCometric
import Cartan.Lib.CayleyParallelHeightPairing
import Cartan.Lib.FoldedFittedCenterHessian

namespace Cartan.Proof

theorem folded_sharp_fitted_distance_cayley_bounds : Cartan.Spec.folded_sharp_fitted_distance_cayley_bounds := by
  intro moving param positive tube cylinder time label height inside small
  have inBand : |height| ≤ 1 / 2 ^ 15 := small.trans (by norm_num)
  have tensor := cylinder.metric time label height inside inBand
  refine ⟨?_, tensor.2.2.1, tensor.2.2.2.1.le⟩
  have frame := FoldedFittedCenterHessian.fitted_frame (time := time) tube inside
  obtain ⟨unit, pairings⟩ := CayleyParallelHeightPairing.height_pairings frame positive height
  apply (CayleyHeightCometric.inverse_height_le unit pairings).trans
  exact (Real.sqrt_le_left (by norm_num)).mp (cylinder.slice time label inside).2.1.le

end Cartan.Proof
