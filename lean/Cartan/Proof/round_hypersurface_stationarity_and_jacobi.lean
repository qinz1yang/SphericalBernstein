import Cartan.Spec.round_hypersurface_stationarity_and_jacobi
import Cartan.Lib.RoundSecondVariation
import Cartan.Lib.RoundEmbeddedSurface

namespace Cartan.Proof

theorem round_hypersurface_stationarity_and_jacobi :
    Cartan.Spec.round_hypersurface_stationarity_and_jacobi := by
  refine ⟨?_, ?_, ?_⟩
  · intro dim surface hsurf
    exact ⟨Cartan.RoundVar.minimal_of_stationary hsurf,
      Cartan.RoundVar.stationary_of_minimal hsurf⟩
  · intro n M _ _ _ _ _ _ embedding hemb
    exact Cartan.RoundVar.closedSurface_of_embedding n M embedding hemb
  · intro k surface hsurf normal speed hν hu
    exact ⟨Cartan.RoundVar.normal_first_variation hsurf hν hu,
      fun hstat => Cartan.RoundVar.normal_second_variation hsurf hν hu hstat⟩

end Cartan.Proof
