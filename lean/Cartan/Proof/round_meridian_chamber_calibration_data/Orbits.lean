import Cartan.Lib.FoldedChamberChordCoordinates
import Cartan.Lib.PhysicalChamberOrbitSigns

noncomputable section

open Set

namespace Cartan.RoundMeridianCalibration

open PhysicalChamberOrbitChords PhysicalChamberOrbitSigns PhysicalChamberForms
  FoldedChamberChordCoordinates

theorem disjoint_orbits (dim : ℕ) :
    chamber.PairwiseDisjoint (fun site => Folded.meridianOrbit dim (reference site)) := by
  intro site hs next hn different
  apply Set.disjoint_left.mpr
  rintro point ⟨axis, unit, rotation, left⟩ ⟨other, otherUnit, otherRotation, right⟩
  have leftSigns := source_nonnegative (mem_box hs)
  have rightSigns := source_nonnegative (mem_box hn)
  have bound := FoldedOrbitChordTransfer.section_chord_le unit otherUnit rotation otherRotation
    (sorted_of_gaps leftSigns.2) (sorted_of_gaps rightSigns.2) leftSigns.1 rightSigns.1
  have equal : placed rotation axis (reference site) = placed otherRotation other (reference next) :=
    left.symm.trans right
  rw [equal, dist_self] at bound
  have wide : next ∈ FoldedLiftChords.chamber := ⟨⟨hn.1.1, hn.1.2.le⟩, (mem_box hn).2⟩
  exact different (parameters_unique wide (mem_box hs) (dist_le_zero.mp bound))

end Cartan.RoundMeridianCalibration
