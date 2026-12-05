import Mathlib

open Set TopologicalSpace

namespace Cartan.CompactMovingFiberLift

theorem continuous_of_unique_foot {Input Ambient Foot : Type*}
    [TopologicalSpace Input] [TopologicalSpace Ambient] [CompactSpace Ambient] [T2Space Ambient]
    [TopologicalSpace Foot] [T2Space Foot]
    {carrier : Input → Compacts Ambient} (moving : Continuous carrier)
    {region : Set Ambient} (inside : ∀ arg, (carrier arg : Set Ambient) ⊆ region)
    {foot : Ambient → Foot} (projection : ContinuousOn foot region)
    {label : Input → Foot} (labels : Continuous label) {lift : Input → Ambient}
    (fiber : ∀ arg point, lift arg = point ↔ point ∈ carrier arg ∧ foot point = label arg) :
    Continuous lift := by
  let incidence : Set (Input × Ambient) := {pair | pair.2 ∈ carrier pair.1}
  have closed : IsClosed incidence := by
    apply isOpen_compl_iff.mp
    have disjointOpen := (Compacts.isOpen_setOfPred_disjoint_coe (α := Ambient)).preimage
      ((moving.comp (continuous_fst (X := Input) (Y := Ambient))).prodMk
        (Compacts.continuous_singleton.comp continuous_snd))
    change IsOpen {pair : Input × Ambient | pair.2 ∉ carrier pair.1}
    simpa [preimage, Set.disjoint_singleton_right] using disjointOpen
  have projected : ContinuousOn (fun pair : Input × Ambient => foot pair.2) incidence :=
    projection.comp continuous_snd.continuousOn fun pair member => inside pair.1 member
  have graphClosed := closed.isClosed_eq projected (labels.comp continuous_fst).continuousOn
  apply continuous_iff_isClosed_graph.mpr
  convert graphClosed using 1
  ext pair
  exact fiber pair.1 pair.2

end Cartan.CompactMovingFiberLift
