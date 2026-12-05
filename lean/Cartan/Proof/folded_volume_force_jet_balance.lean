import Cartan.Spec.folded_volume_force_jet_balance
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedPreparedForceNumerator
import Cartan.Lib.FoldedVolumeForceChartSmooth
import Cartan.Proof.folded_volume_force_jet_balance.Coordinate

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedCenterPreparation SharpContinuation FoldedTubeVolumeJets
open FoldedAngularSpliceAssembly FoldedPrescribedCylinderPullback FoldedPreparedForceNumerator

attribute [local irreducible] roundSection sectionBeta sectionSlice physicalGeometry
set_option maxHeartbeats 1800000

theorem folded_volume_force_jet_balance : Cartan.Spec.folded_volume_force_jet_balance := by
  intro moving dim dimension param tube
  obtain ⟨cutoff, positive, stable⟩ := cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap axis unit sampled frozen jac err time label angle inside short coord
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := stable rows caps (fun band => (ready.1 band).2.2)
  have smooth : ContDiff ℝ ∞ force := ready.2.2.2.2.1
  have paramPos := (FoldedBracketingCoefficients.parameters dimension).1
  have labelHere : coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) := inside
  have angleHere : |coord 2| ≤ 1 / 2 ^ 18 := short.le.trans (by norm_num)
  have ⟨sampleSmooth, jacSmooth, jacPos⟩ := FoldedVolumeForceChartSmooth.sample_and_ratio
    paramPos tube caps buffer smooth unit (coord := coord) (angle := fun pos => pos 2) (by fun_prop) labelHere angleHere
  change ContDiffAt ℝ ∞ sampled coord at sampleSmooth
  change ContDiffAt ℝ ∞ jac coord at jacSmooth
  change 0 < jac coord at jacPos
  have nearLabel : ∀ᶠ pos in 𝓝 coord, pos 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 6))).mem_nhds labelHere
  have zeroSmooth := (FoldedVolumeForceChartSmooth.sample_and_ratio paramPos tube caps buffer smooth unit
    (coord := coord) (angle := fun _ => 0) contDiffAt_const labelHere (by norm_num)).1
  have frozenSmooth : ContDiffAt ℝ ∞ frozen coord := by
    apply (zeroSmooth.div jacSmooth jacPos.ne').congr_of_eventuallyEq
    filter_upwards [nearLabel] with pos valid
    exact congrArg (· / jac pos) (numerator_eq_sample_zero dimension tube buffer ready unit (pos 0) (pos 1) valid)
  have agree : err =ᶠ[𝓝 coord] fun pos => jac pos * (sampled pos - frozen pos) := by
    filter_upwards [nearLabel, jacSmooth.continuousAt.eventually_ne jacPos.ne'] with pos valid nonzero
    have split := error_eq_flux_sub dimension tube buffer force axis pos valid
    change err pos = jac pos * sampled pos - numerator dim sectionMap (pos 0) (pos 1) at split
    rw [split, mul_sub]
    change _ = jac pos * sampled pos - jac pos * (numerator dim sectionMap (pos 0) (pos 1) / jac pos)
    rw [mul_comm (jac pos) (_ / _), div_mul_cancel₀ _ nonzero]
  exact ⟨agree.self_of_nhds, FoldedVolumeForceJetCalculus.balance_of_germ agree
    (jacSmooth.differentiableAt (by simp)) (sampleSmooth.differentiableAt (by simp)) (frozenSmooth.differentiableAt (by simp))⟩

end Cartan.Proof
