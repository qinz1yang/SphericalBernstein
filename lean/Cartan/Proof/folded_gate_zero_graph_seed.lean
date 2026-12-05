import Cartan.Spec.folded_gate_zero_graph_seed
import Cartan.Proof.cartan_folded_smoothed_slice_buffer
import Cartan.Lib.FoldedSeedTraceEquation
import Cartan.Lib.FoldedSeedOrbitClosure

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedCenterPreparation

theorem folded_gate_zero_graph_seed : Cartan.Spec.folded_gate_zero_graph_seed := by
  intro moving dim lower param tube
  have positive : 0 < param := by
    have large : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cutoff, cutoffPos, fine⟩ := cartan_folded_smoothed_slice_buffer moving dim lower tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap
  have cap : SmoothCapRows (fittedRows moving param) rows := fun band =>
    ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer := fine rows cap (fun band => (ready.1 band).2.2)
  have unit (beta label : ℝ) : ‖sectionMap beta label‖ = 1 :=
    FoldedSectionNormalization.roundSection_unit moving rows beta label (FoldedAxialRowCoordinates.factors_positive tube
      (FoldedBufferRadialRecovery.radius_mem beta) label)
  obtain ⟨_, ⟨initial, embedding, image⟩, _, _, _, _, _, error⟩ := ready
  have closed : IsClosed (orbitImage dim (dilatedSection param sectionMap)) :=
    image ▸ (isCompact_range embedding.isEmbedding.continuous).isClosed
  have graphImage := FoldedSeedOrbitClosure.full_range positive tube rows cap (fun beta radial label valid =>
    FoldedSeedMeridian.zero_graph_eq positive buffer radial valid (unit beta label)) closed
  refine ⟨initial, ⟨embedding, image.trans graphImage.symm, ?_, ?_, ?_, ?_⟩, ?_, image⟩
  · exact continuous_const.continuousOn
  · exact contDiff_const.contDiffOn
  · intros
    simp
  · intro beta label inside axis axisUnit
    simpa only [sub_zero, one_mul] using FoldedSeedTraceEquation.center_equation positive buffer unit
      (fun vector vecUnit time angular member => (error vector vecUnit time angular 0 member (by norm_num)).1) inside axisUnit
  · constructor
    · intro time label valid
      norm_num
    · intro time label valid
      norm_num [slopeSq, derivAxis]

end Cartan.Proof
