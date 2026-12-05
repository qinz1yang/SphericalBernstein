import Cartan.Spec.folded_sharp_cayley_height_hessian_regular_entries
import Cartan.Lib.CayleyCompactHessianReadings
import Cartan.Lib.FoldedBufferRadialRecovery
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedSquareTube FoldedInvariantTubeJetMetric
open FoldedSixJetRowChart FoldedSixJetInverseChart CayleyCompactHessianReadings
open FoldedBarrierRawEuler (wall)

attribute [local irreducible] Folded.roundSection Folded.fittedRows
set_option maxRecDepth 5000

theorem folded_sharp_cayley_height_hessian_regular_entries : Cartan.Spec.folded_sharp_cayley_height_hessian_regular_entries := by
  intro moving dim dimension param tube window compact eps he
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  let intervals : Fin 3 → Set ℝ := ![window,Icc 0 wall,Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let box : Set Triple := univ.pi intervals
  have hc : IsCompact box := isCompact_univ_pi (fun axis => by fin_cases axis <;> first | exact compact | exact isCompact_Icc)
  let near := fun (change : Parameter) (site : Triple) => RadialDescent (sectionAt moving param change) → ∀ row col,
    |value (angularSlice moving param) param site row col - value (points moving param change) param site row col| ≤ eps
  have uniform := hc.eventually_forall_of_forall_eventually (P := near) (fun site h =>
    close_near hp tube he (pos := site) (h 1 (mem_univ _)) (abs_le.mpr (h 2 (mem_univ _))))
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨bufferCut,hb,bufferFor⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  let cutoff := min bufferCut (radius/2)
  have hcut : 0 < cutoff := lt_min hb (half_pos hr)
  refine ⟨cutoff,hcut,?_⟩
  intro rows force ready prepared fitted time label height ht hl ha coord row col _ _
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have jets : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have buf := bufferFor rows caps (FoldedCapRowCurvatureControl.enlarge jets (min_le_left ..))
  obtain ⟨change,size,reps⟩ := FoldedSixJetRowChart.represents_rows hcut caps jets
  have secEq : sectionAt moving param change = roundSection moving rows := by
    funext beta angle
    exact SquareRoundSpatialModel.round_congr _ _ fun band => reps band _
      (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have inBall : dist change 0 < radius := by
    rw [dist_zero_right]; exact size.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  let pos : Triple := ![time,label,height]
  have inBox : pos ∈ box := by
    intro idx _; fin_cases idx
    · exact ht
    · exact Ioo_subset_Icc_self hl
    · exact abs_le.mp ha.le
  have bound := ball (y := change) inBall pos inBox (secEq.symm ▸ buf.radial) row col
  change |value (angularSlice moving param) param pos row col - value (sectionSlice (sectionAt moving param change)) param pos row col| ≤ eps at bound
  rw [secEq] at bound
  have valid : pos 1 ∈ Icc 0 wall := Ioo_subset_Icc_self hl
  have small : |pos 2| ≤ 1/2^18 := ha.le.trans (by norm_num)
  have fitRank := CayleyBufferedMeridianRank.fitted_rank hp tube valid small
  have frame := FoldedSignedTraceRegularFrame.frame_at tube (fun band => (caps band).1) buf time
    (show label ∈ FoldedSignedTraceRegularFrame.interior from ⟨by linarith [hl.1,Real.pi_pos],hl.2⟩)
  have prepRank := CayleyBufferedMeridianRank.rank hp buf valid small frame
  unfold value at bound
  rw [CayleyMeridianHessianReadout.reading_eq (fitRank.2.2 hl) fitRank.1 fitRank.2.1,
    CayleyMeridianHessianReadout.reading_eq (prepRank.2.2 hl) prepRank.1 prepRank.2.1] at bound
  exact bound

end Cartan.Proof
