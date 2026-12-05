import Cartan.Spec.folded_meridian_graph_realization
import Cartan.Lib.FoldedGraphCoherence
import Cartan.Lib.FoldedGraphDescent

namespace Cartan.Proof

theorem folded_meridian_graph_realization : Cartan.Spec.folded_meridian_graph_realization := by
  intro data dim dimPositive param positive tube rows
  apply FoldedGraphDescent.realize dimPositive (FoldedGraphSection.physical data rows param)
  · intro rep
    exact FoldedGraphSection.physical_unit data rows positive tube rep.beta rep.label rep.label_mem
  · exact FoldedGraphCoherence.consistent data rows positive

end Cartan.Proof
