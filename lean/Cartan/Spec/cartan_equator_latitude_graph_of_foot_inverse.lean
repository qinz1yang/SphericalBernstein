import Cartan.Defs
import Cartan.Lib.EquatorDeformationFoot

namespace Cartan.Spec

/-- For sphere-valued equator images with a bijective projected parametrization and smooth local inverses, principal latitude gives one ambient height. It is zero and smooth at the initial equator and its graphs equal the varied sets for all small times, with every height strictly between the two pole angles. -/
def cartan_equator_latitude_graph_of_foot_inverse : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); let foot := Cartan.Polar.equatorFoot k; (∀ point ∈ base, family (0, point) = point) → Filter.Eventually (fun time : ℝ => ∀ point ∈ base, ‖family (time, point)‖ = 1) (nhds (0 : ℝ)) → (∀ point ∈ base, ContDiffAt ℝ Cartan.Round.smoothOrder (fun arg : ℝ × Cartan.Vec (k + 6) => family (arg.1, foot arg.2)) (0, point)) → (∀ point ∈ base, Cartan.Polar.HasLocalEquatorFootInverse k family point) → Filter.Eventually (fun time : ℝ => Set.BijOn (fun point => foot (family (time, point))) base base) (nhds (0 : ℝ)) → ∃ height : ℝ × Cartan.Vec (k + 6) → ℝ, (∀ point ∈ base, height (0, point) = 0) ∧ (∀ point ∈ base, ContDiffAt ℝ Cartan.Round.smoothOrder height (0, point)) ∧ Filter.Eventually (fun time : ℝ => ∀ point ∈ base, |height (time, point)| < Real.pi / 2) (nhds (0 : ℝ)) ∧ Filter.EventuallyEq (nhds (0 : ℝ)) (Cartan.Polar.variedSurface (Cartan.Polar.equator k) family) (fun time => Cartan.Round.graph (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) (fun point => height (time, point)))

end Cartan.Spec
