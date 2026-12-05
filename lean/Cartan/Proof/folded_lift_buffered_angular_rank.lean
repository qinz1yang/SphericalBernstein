import Cartan.Glue.folded_lift_buffered_angular_rank
import Cartan.Proof.folded_round_section_offbinding_unit_c1
import Cartan.Proof.buffered_meridian_signed_axial_slope
import Cartan.Proof.buffered_meridian_physical_chord
import Cartan.Proof.buffered_physical_orbit_scales
import Cartan.Lib.FoldedFullOrbitChords
import Cartan.Lib.SpherePointwiseChordRank

open Filter Topology Metric

namespace Cartan.Proof

theorem folded_lift_buffered_angular_rank : Cartan.Spec.folded_lift_buffered_angular_rank := by
  apply Cartan.Glue.folded_lift_buffered_angular_rank folded_round_section_offbinding_unit_c1
    buffered_meridian_signed_axial_slope buffered_meridian_physical_chord buffered_physical_orbit_scales
    FoldedFullOrbitChords.meridian_chords_lift
  intro dim ambient lift point chord smooth
  obtain ⟨bound, _, radius, positive, compare⟩ := chord
  apply SpherePointwiseChordRank.injective_mfderiv_of_chords (smooth.mdifferentiableAt (by simp [Round.smoothOrder])) (bound := bound)
  filter_upwards [Metric.ball_mem_nhds point positive] with arg member
  exact compare arg (Set.mem_univ _) member

end Cartan.Proof
