import Cartan.Spec.round_codimension_one_full_rank_embedding
import Cartan.Lib.BoundarylessFullRankImmersion

open Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

theorem round_codimension_one_full_rank_embedding : Cartan.Spec.round_codimension_one_full_rank_embedding := by
  intro dim lift injective_lift regular
  have smooth : ContMDiff (𝓡 dim) (𝓡 (dim + 1)) ∞ lift := fun point => (regular point).1
  exact ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by simp) smooth
    (fun point => (regular point).2), (smooth.continuous.isClosedEmbedding injective_lift).isEmbedding⟩

end Cartan.Proof
