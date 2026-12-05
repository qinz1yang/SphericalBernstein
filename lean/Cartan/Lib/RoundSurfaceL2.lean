import Cartan.Lib.RoundPatchCalculus

open MeasureTheory

namespace Cartan.RoundSurfaceL2

noncomputable def traceNorm {dim : ℕ} (surface : Set (Sphere (dim + 5)))
    (field : Vec (dim + 6) → ℝ) : ℝ :=
  Real.sqrt (∫ point in Round.inSpace surface, (field point) ^ 2 ∂μH[(dim : ℝ) + 4])

end Cartan.RoundSurfaceL2
