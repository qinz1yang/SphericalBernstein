import Cartan.Spec.folded_prescribed_frozen_tube_jet_stability
import Cartan.Spec.folded_frozen_jet_cap_agreement
import Cartan.Spec.folded_frozen_weighted_trace_window_jet
import Cartan.Spec.folded_frozen_reciprocal_ratio_window_jet
import Cartan.Spec.folded_frozen_active_cometric_window
import Cartan.Spec.folded_frozen_product_jet_window_transfer

namespace Cartan.Glue

open Folded FoldedFrozenJetWindow FoldedPrescribedCylinderPullback FoldedSlabPrescribedForce

theorem folded_prescribed_frozen_tube_jet_stability :
    Cartan.Spec.folded_frozen_jet_cap_agreement →
    Cartan.Spec.folded_frozen_weighted_trace_window_jet →
    Cartan.Spec.folded_frozen_reciprocal_ratio_window_jet →
    Cartan.Spec.folded_frozen_active_cometric_window →
    Cartan.Spec.folded_frozen_product_jet_window_transfer →
    Cartan.Spec.folded_prescribed_frozen_tube_jet_stability := by
  intro caps traceJet ratioJet cometric productJet moving dim dimension param tube cylinder fitted
  intro loss positive valueBound gradientBound bounds
  obtain ⟨radius, radiusPos, exterior⟩ := caps moving dim dimension tube
  have interior := productJet moving dim radius (traceJet moving dim dimension tube radius radiusPos)
    (ratioJet moving dim dimension tube cylinder radius radiusPos)
    (cometric moving dim dimension tube radius radiusPos) loss positive
  obtain ⟨cutoff, cutPos, atCut⟩ := interior.and exterior
  refine ⟨cutoff, cutPos, ?_⟩
  intro rows force prepared
  let actual := roundSection moving rows
  change ChartJetBounds param actual (frozenForce dim actual) (valueBound + loss) (gradientBound + loss)
  intro logq label angle inLabel inAngle
  let site : Coords 3 := ![logq, label, angle]
  have regular : Regular site := ⟨inLabel, inAngle⟩
  have reference : (readings dim fitted site).1 ≤ valueBound ∧ (readings dim fitted site).2 ≤ gradientBound :=
    bounds logq label angle inLabel inAngle
  change (readings dim actual site).1 ≤ valueBound + loss ∧ (readings dim actual site).2 ≤ gradientBound + loss
  obtain ⟨inside, outside⟩ := atCut rows force prepared
  by_cases inRange : |site 0| ≤ radius
  · obtain ⟨valueLoss, gradientLoss⟩ := inside site ⟨inRange, regular⟩
    have transfer {next base bound : ℝ} (error : |next - base| ≤ loss) (ceiling : base ≤ bound) :
        next ≤ bound + loss := by linarith only [(abs_le.mp error).2, ceiling]
    exact ⟨transfer valueLoss reference.1, transfer gradientLoss reference.2⟩
  · rw [outside site regular (lt_of_not_ge inRange)]
    exact ⟨reference.1.trans (le_add_of_nonneg_right positive.le),
      reference.2.trans (le_add_of_nonneg_right positive.le)⟩

end Cartan.Glue
