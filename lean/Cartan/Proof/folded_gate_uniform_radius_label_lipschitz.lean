import Cartan.Spec.folded_gate_uniform_radius_label_lipschitz
import Cartan.Lib.FoldedUniformRadiusJet
import Cartan.Lib.FoldedUniformSignedBox
import Cartan.Lib.FoldedBracketingCoefficients

namespace Cartan.Proof

theorem folded_gate_uniform_radius_label_lipschitz : Cartan.Spec.folded_gate_uniform_radius_label_lipschitz := by
  intro moving dim large param tube rows cap sectionMap buffer force top _
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters large).1
  obtain ⟨bound, nonneg, control⟩ := FoldedUniformRadiusJet.uniform_partials positive tube rows cap buffer top
  let constant : NNReal := ⟨bound, nonneg⟩
  refine ⟨4 * constant, ?_⟩
  intro time _ map height solution jet
  exact FoldedUniformSignedBox.fourfold_bound constant solution.continuousHeight solution.smoothHeight
    solution.odd (control height jet)

end Cartan.Proof
