import Cartan.Defs
import Cartan.Lib.EquatorDeformationFoot

namespace Cartan.Spec

/-- Continuity of the retracted family, the initial identity and local projected inverses give a bijection of the whole equator for every sufficiently small time. -/
def cartan_equator_foot_bijective_near_zero : Prop :=
  ∀ (k : ℕ) (family : ℝ × Cartan.Vec (k + 6) → Cartan.Vec (k + 6)), let base := Cartan.Round.inSpace (Cartan.Polar.equator k); let foot := Cartan.Polar.equatorFoot k; (∀ point ∈ base, family (0, point) = point) → (∀ point ∈ base, ContinuousAt (fun arg : ℝ × Cartan.Vec (k + 6) => family (arg.1, foot arg.2)) (0, point)) → (∀ point ∈ base, Cartan.Polar.HasLocalEquatorFootInverse k family point) → Filter.Eventually (fun time : ℝ => Set.BijOn (fun point => foot (family (time, point))) base base) (nhds (0 : ℝ))

end Cartan.Spec
