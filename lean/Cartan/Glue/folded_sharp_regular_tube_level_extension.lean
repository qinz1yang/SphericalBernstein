import Cartan.Spec.folded_sharp_regular_tube_level_extension
import Cartan.Spec.folded_prepared_slice_hessian_coefficients
import Cartan.Spec.folded_level_signed_slice_frames
import Cartan.Spec.folded_level_signed_distance_gradient
import Cartan.Spec.folded_level_principal_distance_jet
import Cartan.Spec.folded_level_distance_jet_regularity
import Cartan.Spec.folded_level_principal_jet_contraction

namespace Cartan.Glue

set_option maxHeartbeats 1600000 in
theorem folded_sharp_regular_tube_level_extension :
    Cartan.Spec.folded_prepared_slice_hessian_coefficients →
    Cartan.Spec.folded_level_signed_slice_frames →
    Cartan.Spec.folded_level_signed_distance_gradient →
    Cartan.Spec.folded_level_principal_distance_jet →
    Cartan.Spec.folded_level_distance_jet_regularity →
    Cartan.Spec.folded_level_principal_jet_contraction →
    Cartan.Spec.folded_sharp_regular_tube_level_extension := by
  intro prepare reflect gradient principal regular contract moving dim dimension param tube cylinder
  have paramPos : 0 < param := by
    dsimp [param, SharpContinuation.parameter]
    have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith)
  obtain ⟨cutoff, positive, prepared⟩ := prepare moving dim dimension tube cylinder 1 zero_lt_one
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap height graph model
  obtain ⟨_, smooth, _, budget⟩ := prepared rows force ready
  have frames := reflect moving rows param smooth budget
  have first := gradient param paramPos sectionMap frames height graph model
  have second := principal param paramPos sectionMap frames height graph model first
  refine ⟨FoldedParallelLevelJet.coefficient graph.distance, regular graph, ?_⟩
  intro logq label signed angle small rotation time clock
  have labelMem : label ∈ SharpContinuation.labels := by
    change -(Real.pi / 6) ≤ label ∧ label ≤ Real.pi / 6
    exact ⟨(abs_lt.mp signed.2).1.le, (abs_lt.mp signed.2).2.le⟩
  exact contract (Folded.sectionSlice sectionMap) param logq label angle graph.distance _ small
    (model.on_ray logq label labelMem angle small rotation time clock).2.2.1
    (frames logq label signed).2.2 (second logq label signed angle small rotation time clock)

end Cartan.Glue
