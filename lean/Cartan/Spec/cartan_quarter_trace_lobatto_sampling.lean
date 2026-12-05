import Cartan.Defs
import Cartan.Lib.QuarterFrozenTrace
import Cartan.Lib.AxialPolynomialSampling

namespace Cartan.Spec

/-- On the quarter Lobatto grid a Hilbert-space curve with radius-eight ellipse bound M and nodal norm bound B has norm at most (8/7)B + M/2^120 throughout the quarter interval. -/
def cartan_quarter_trace_lobatto_sampling : Prop :=
  ∀ (space : Type) [NormedAddCommGroup space] [InnerProductSpace ℂ space] [CompleteSpace space] (curve : ℂ → space) (bound sampleBound : ℝ), Cartan.AxialSampling.ellipseBound (fun point : ℂ => curve ((1 - point) / 8)) 8 bound → (∀ index : Fin 129, ‖curve (Cartan.QuarterFrozenTrace.node index : ℂ)‖ ≤ sampleBound) → ∀ target ∈ Set.Icc (0 : ℝ) (1 / 4), ‖curve (target : ℂ)‖ ≤ 8 / 7 * sampleBound + bound / 2 ^ 120

end Cartan.Spec
