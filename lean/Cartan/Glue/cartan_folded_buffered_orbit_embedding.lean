import Cartan.Spec.cartan_folded_buffered_orbit_embedding
import Cartan.Spec.folded_meridian_graph_realization
import Cartan.Spec.folded_lift_smooth_matrix_locus
import Cartan.Spec.folded_lift_binding_differential
import Cartan.Spec.folded_lift_buffered_injectivity
import Cartan.Spec.folded_lift_buffered_angular_rank
import Cartan.Spec.round_codimension_one_full_rank_embedding

namespace Cartan.Glue

theorem cartan_folded_buffered_orbit_embedding :
    Cartan.Spec.folded_meridian_graph_realization →
    Cartan.Spec.folded_lift_smooth_matrix_locus →
    Cartan.Spec.folded_lift_binding_differential →
    Cartan.Spec.folded_lift_buffered_injectivity →
    Cartan.Spec.folded_lift_buffered_angular_rank →
    Cartan.Spec.round_codimension_one_full_rank_embedding →
    Cartan.Spec.cartan_folded_buffered_orbit_embedding := by
  intro realize smoothMatrix binding injective angularRank embed data dim dimBound param tube rows caps sectionMap buffer
  have dimReal : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimBound
  have positive : 0 < param := div_pos (by norm_num) (by linarith)
  obtain ⟨lift, graph, image⟩ := realize data dim (by omega) param positive tube rows
  have smoothRows := fun band => (caps band).1
  refine ⟨lift, embed (dim + 4) lift (injective data dim param positive tube rows buffer lift graph) ?_, image⟩
  intro point
  by_cases atBinding : Cartan.FoldedOrbitLift.matrixPart point = 0
  · exact binding data dim param positive tube rows caps lift graph point atBinding
  · have smooth := smoothMatrix data dim param positive tube rows smoothRows lift graph point atBinding
    exact ⟨smooth, angularRank data dim param positive tube rows smoothRows buffer lift graph point atBinding smooth⟩

end Cartan.Glue
