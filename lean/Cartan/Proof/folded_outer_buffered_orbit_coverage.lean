import Cartan.Spec.folded_outer_buffered_orbit_coverage
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Proof.round_normal_graph_tube_and_operator
import Cartan.Lib.FoldedSheetTubeReaders
import Cartan.Lib.FoldedSheetGraphPatch
import Cartan.Lib.OuterBufferedRayNeighborhood
import Cartan.Lib.OuterGraphAxialDensity

noncomputable section

open Set Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation FoldedOuterMeridian FoldedSheetOrbitLocalization Round
open OuterBufferedRayProjection OuterBufferedRayNeighborhood

set_option maxHeartbeats 1600000 in
theorem folded_outer_buffered_orbit_coverage : Cartan.Spec.folded_outer_buffered_orbit_coverage := by
  intro moving dim large param tube rows caps sectionMap buffer base height normal pres signed cut cutPos
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  obtain ⟨ray, forward⟩ := folded_doubled_forward_orbit_rays moving param positive tube rows caps buffer
  obtain ⟨chart⟩ := folded_doubled_inverse_ray_coordinates moving param positive tube rows caps buffer ray forward
  obtain ⟨width, widthPos, contains⟩ := uniform_neighborhood positive tube buffer forward chart pres signed.closed.2.1 cutPos
  obtain ⟨tubeWidth, tubePos, coords, _, _⟩ := round_normal_graph_tube_and_operator (dim+4) (by omega)
    base normal signed.closed signed.unit
  refine ⟨min width tubeWidth, lt_min widthPos tubePos, ?_⟩
  intro offset smooth jet image
  have short (foot) (member : foot ∈ inSpace base) : |offset foot| < min width tubeWidth := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using jet 0 (by decide) foot member
  have inTube (foot) (member : foot ∈ inSpace base) := (short foot member).trans_le (min_le_right width tubeWidth)
  obtain ⟨reader⟩ := FoldedSheetTubeReaders.exists_readers signed.closed signed.unit coords smooth
  obtain ⟨closed, _, _⟩ := FoldedSheetGraphPatch.geometry signed.closed signed.connected signed.unit smooth reader.foot
    (fun foot member => (reader.identities member (inTube foot member)).1)
    (fun foot member => (reader.smooth foot member _ (inTube foot member)).1.differentiableAt (by simp))
  refine ⟨closed.2.1.isClosed, ?_⟩
  intro point member above
  let exterior := {other : Sphere (dim+5) | cut < pointRadius other}
  have opened : IsOpen exterior := isOpen_lt continuous_const (pointRadius_continuous dim)
  have dense := OuterGraphAxialDensity.dense_on_regular (by omega) closed.2.2 member
  apply closure_mono _ (opened.inter_closure ⟨above, dense⟩)
  rintro other ⟨inZone, onGraph, away⟩
  refine ⟨onGraph, ?_⟩
  have near : other ∈ Metric.thickening width base := by
    obtain ⟨foot, footMem, placed⟩ := onGraph
    obtain ⟨old, oldMem, rfl⟩ := footMem
    have ambient : old.val ∈ inSpace base := ⟨old, oldMem, rfl⟩
    obtain ⟨unit, perp⟩ := RoundVar.unitNormal_at signed.closed.2.2 signed.unit ambient
    apply Metric.mem_thickening_iff.mpr
    refine ⟨old, oldMem, ?_⟩
    change dist other.val old.val < width
    rw [dist_eq_norm, ← placed]
    exact (NormalTube.dist_normalPoint_le (mem_sphere_zero_iff_norm.mp old.property) unit perp _).trans_lt
      ((short old.val ambient).trans_le (min_le_left width tubeWidth))
  exact hit_of_projection positive tube buffer forward chart cutPos inZone away (contains other near inZone)

end Cartan.Proof
