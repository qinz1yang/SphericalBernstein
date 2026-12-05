import Cartan.Spec.folded_sharp_core_slab
import Cartan.Spec.folded_core_slab_level_presentation
import Cartan.Spec.folded_core_slab_tangent_projection
import Cartan.Spec.folded_core_slab_distance_tensor
import Cartan.Spec.folded_core_slab_parallel_trace
import Cartan.Spec.folded_core_slab_prescribed_trace
import Cartan.Spec.compact_signed_strip_quadratic_comparison
import Cartan.Lib.FoldedCoreSlabComparison

namespace Cartan.Glue

theorem folded_sharp_core_slab :
    Cartan.Spec.folded_core_slab_level_presentation → Cartan.Spec.folded_core_slab_tangent_projection →
    Cartan.Spec.folded_core_slab_distance_tensor → Cartan.Spec.folded_core_slab_parallel_trace →
    Cartan.Spec.folded_core_slab_prescribed_trace → Cartan.Spec.compact_signed_strip_quadratic_comparison →
    Cartan.Spec.folded_sharp_core_slab := by
  intro level tangent tensor parallel prescribed comparison moving dim dimension param forces tube cylinder
  obtain ⟨cutoff, cutoffPos, common⟩ := (level moving dim dimension tube cylinder).and <|
    (tangent moving dim dimension tube cylinder).and <| (tensor moving dim dimension tube cylinder).and <|
    (parallel moving dim dimension forces tube cylinder).and (prescribed moving dim dimension forces tube cylinder)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force prepared sectionMap small time inTime map height solution gate boundary nonnegative slices
  obtain ⟨levelAt, tangentAt, tensorAt, parallelAt, prescribedAt⟩ := common rows force prepared
  obtain ⟨graph, model⟩ := levelAt time inTime map height solution gate
  have dimLower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have denom : 0 < (dim : ℝ) - 1 := by linarith
  have paramPos : 0 < param := div_pos (by norm_num) denom
  have paramLe : param ≤ 1 := (div_le_iff₀ denom).mpr (by linarith)
  exact FoldedCoreSlab.heightOn_of_buffer_estimates comparison paramPos paramLe model gate.1
    (tangentAt height solution.smoothHeight solution.odd gate graph model)
    (tensorAt height gate.1 graph model) (parallelAt height gate.1 graph model)
    (prescribedAt small time inTime map height solution gate graph model) nonnegative slices

end Cartan.Glue
