import Cartan.Lib.InteriorMollifierBounds
import Cartan.Lib.HolderFieldCalculus

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cartan.AmbientHolderLoadMollification

open PhysicalHolderJetBounds PhysicalHolderAmbient HolderFieldCalculus InteriorJetAveraging

theorem smooth_family {dim : ℕ} (field : Ambient dim 0) :
    ∃ family : ℕ → Vec (dim + 6) → ℝ,
      (∀ index, ContDiff ℝ ∞ (family index)) ∧
      (∀ index point, ‖family index point‖ ≤ ‖field‖) ∧
      (∀ index point other, ‖family index point - family index other‖ ≤ ‖field‖ * HolderFieldCalculus.weight point other) ∧
      ∀ point, Tendsto (fun index => family index point) atTop (𝓝 (valueMap field point)) := by
  let scale (index : ℕ) := 1 / ((index : ℝ) + 1)
  have regular : Continuous (valueMap field) := (contDiffOn_univ.mp (jetBound_norm field).regular).continuous
  refine ⟨fun index => average (scale index) (valueMap field), ?_, ?_, ?_, ?_⟩
  · intro index
    exact smooth_average (by dsimp [scale]; positivity) regular
  · intro index point
    exact norm_average_le fun shift _ => norm_contDiffHolderSpace_apply_le field _
  · intro index point other
    apply InteriorMollifierBounds.difference_bound regular
    intro shift _
    change ‖field (point - scale index • shift) - field (other - scale index • shift)‖ ≤ _
    simpa only [HolderFieldCalculus.weight, sub_sub_sub_cancel_right] using
      oscillation field (point - scale index • shift) (other - scale index • shift)
  · intro point
    exact (tendsto_average regular point).comp tendsto_one_div_add_atTop_nhds_zero_nat

end Cartan.AmbientHolderLoadMollification
