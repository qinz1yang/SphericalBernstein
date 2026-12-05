import Cartan.Spec.folded_frozen_product_jet_window_transfer
import Cartan.Proof.folded_frozen_product_jet_window_transfer.Readings
import Cartan.Proof.folded_frozen_product_jet_window_transfer.Control

namespace Cartan.Proof

open FoldedFrozenJetWindow SharpContinuation FrozenProductJetTransfer

theorem folded_frozen_product_jet_window_transfer : Cartan.Spec.folded_frozen_product_jet_window_transfer := by
  intro moving dim radius
  dsimp only
  intro numControl recControl metricControl loss positive
  have controlled : BoundedControl moving dim radius (inputs dim) :=
    pair_control numControl.1 (pair_control recControl.1 metricControl)
  have near := continuous_control controlled continuous_evaluate loss positive
  obtain ⟨cutoff, cutPos, fine⟩ := near.and (numControl.2.2.and recControl.2.2)
  refine ⟨cutoff, cutPos, fun rows force ready site inside => ?_⟩
  obtain ⟨close, numDiff, recDiff⟩ := fine rows force ready
  have estimate := close site inside
  rw [← readings_eq _ _ _ (numDiff site inside) (recDiff site inside),
    ← readings_eq _ _ _ (numControl.2.1 site inside) (recControl.2.1 site inside)] at estimate
  simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using estimate

end Cartan.Proof
