import Cartan.Spec.cartan_physical_trial_index_planes
import Cartan.Lib.PhysicalTrialCoreGram

namespace Cartan.Proof

theorem cartan_physical_trial_index_planes : Cartan.Spec.cartan_physical_trial_index_planes := by
  intro dim center hdim stretch bounds trials
  have dim_ge : 2 ≤ dim := by rcases hdim with rfl | rfl <;> decide
  have hs : 0 < (center.baseStretch : ℝ) := by exact_mod_cast stretch
  exact ⟨PhysicalTrialCoreGram.negative_plane dim_ge hs bounds trials true,
    PhysicalTrialCoreGram.negative_plane dim_ge hs bounds trials false⟩

end Cartan.Proof
