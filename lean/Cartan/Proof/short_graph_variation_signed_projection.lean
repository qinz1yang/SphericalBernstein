import Cartan.Spec.short_graph_variation_signed_projection
import Cartan.Lib.ShortGraphFullAreaLinearForm

namespace Cartan.Proof

theorem short_graph_variation_signed_projection : Cartan.Spec.short_graph_variation_signed_projection := by
  intro dim center normal tube test testRegular
  refine ⟨PhysicalPolarTestAverage.projected test, PhysicalPolarTestAverage.projected_signed center testRegular, ?_⟩
  intro height signed short
  obtain ⟨form, represents⟩ := ShortGraphFullAreaLinearForm.fullFirstArea_representation tube signed.regular short
  exact PhysicalPolarJetPairing.projection_preserves tube signed form represents testRegular

end Cartan.Proof
