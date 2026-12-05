import Cartan.Defs
import Cartan.Lib.RoundGraphDefect

namespace Cartan.Spec

/-- A field agreeing with the graph defect in every patch is locally the evaluation of one smooth finite-dimensional function of real time, ambient position, and the ambient height two-jet on the surface. -/
def round_graph_defect_smooth_jet_model : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) (normal : Cartan.Vec (dim + 6) → Cartan.Vec (dim + 6)) (force : Cartan.Vec (dim + 6) → ℝ) (time : ℝ), Cartan.Round.ClosedSurface (dim + 4) surface → Cartan.Round.UnitNormal (dim + 4) (Cartan.Round.inSpace surface) normal → ContDiff ℝ Cartan.Round.smoothOrder force → ∀ (collar : Cartan.SignedNormalHolderChart.Collar dim surface) (values : ℝ × collar.sections 2 → Cartan.Vec (dim + 6) → ℝ), (∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Cartan.RoundGraphDefect.HasPatchValues surface normal force pair.1 (collar.rep pair.2) (values pair)) → ∃ symbol : Cartan.RoundGraphDefect.JetSymbol (dim + 6), ContDiff ℝ Cartan.Round.smoothOrder symbol ∧ ∀ᶠ pair : ℝ × collar.sections 2 in nhds (time, 0), Set.EqOn (Cartan.RoundGraphDefect.sample symbol pair.1 (collar.rep pair.2)) (values pair) (Cartan.Round.inSpace surface)

end Cartan.Spec
