import Cartan.Spec.folded_gate_local_time_homeomorphism
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_gate_meridian_coorientation
import Cartan.Spec.folded_gate_round_jacobi_kernel
import Cartan.Spec.round_signed_prescribed_implicit_graph
import Cartan.Spec.folded_gate_short_normal_equation_iff
import Cartan.Spec.folded_upgrade_fixed_normal_jets

namespace Cartan.Glue

open Set Filter Topology
open Folded FoldedCenterPreparation SharpContinuation FoldedGateImages FoldedGateNormalChart

private theorem localHomeomorph_of_image_germs {dim : ℕ}
    {gate : Set (unitInterval × Surface dim)}
    (germs : ∀ point : gate, ∃ branch : unitInterval → Surface dim,
      branch point.val.1 = point.val.2 ∧ ContinuousAt branch point.val.1 ∧
      (∀ᶠ time in 𝓝 point.val.1, (time, branch time) ∈ gate) ∧
      ∀ᶠ other : gate in 𝓝 point, other.val.2 = branch other.val.1) :
    IsLocalHomeomorph (fun point : gate => point.val.1) := by
  let projection : gate → unitInterval := fun point => point.val.1
  have continuous : Continuous projection := continuous_fst.comp continuous_subtype_val
  have openMap : IsOpenMap projection := by
    intro region regionOpen
    obtain ⟨ambient, ambientOpen, rfl⟩ := isOpen_induced_iff.mp regionOpen
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨point, member, rfl⟩
    obtain ⟨branch, value, cont, inside, _⟩ := germs point
    have reaches : Tendsto (fun time => (time, branch time)) (𝓝 point.val.1) (𝓝 point.val) := by
      simpa only [id_eq, value, Prod.eta] using
        ((continuousAt_id (x := point.val.1)).prodMk cont).tendsto
    filter_upwards [inside, reaches.eventually (ambientOpen.mem_nhds member)] with time inGate inRegion
    exact ⟨⟨(time, branch time), inGate⟩, inRegion, rfl⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro point
  obtain ⟨branch, _, _, _, unique⟩ := germs point
  obtain ⟨region, covered, opened, member⟩ := eventually_nhds_iff.mp unique
  refine ⟨region, opened.mem_nhds member, .of_continuous_injective_isOpenMap
    (continuous.comp continuous_subtype_val) ?_ (openMap.domRestrict opened)⟩
  intro left right sameTime
  have times : left.val.val.1 = right.val.val.1 := sameTime
  exact Subtype.ext (Subtype.ext (Prod.ext times ((covered left.val left.property).trans
    ((congrArg branch times).trans (covered right.val right.property).symm))))

theorem folded_gate_local_time_homeomorphism :
    Spec.cartan_folded_smoothed_slice_buffer →
    Spec.folded_gate_meridian_coorientation →
    Spec.folded_gate_round_jacobi_kernel →
    Spec.round_signed_prescribed_implicit_graph →
    Spec.folded_gate_short_normal_equation_iff →
    Spec.folded_upgrade_fixed_normal_jets →
    Spec.folded_gate_local_time_homeomorphism := by
  intro prepare orient transfer implicitGraph compareGraph capture moving dim dimension param tube _
  obtain ⟨cutoff, positive, bufferAt⟩ := prepare moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap gate upgrade kernel improved
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have buffer : SectionBuffer sectionMap := bufferAt rows caps (fun band => (ready.1 band).2.2)
  have signedForce : SignedForce dim force :=
    ⟨ready.2.2.2.2.1, ready.2.2.2.2.2.1, ready.2.2.2.2.2.2.1⟩
  apply localHomeomorph_of_image_germs
  intro point
  obtain ⟨map, height, solution, jet, image⟩ := point.property
  have strict := improved point.val.1 point.val.1.property map height solution jet
  obtain ⟨normal, geometry, alignment, equation⟩ := orient moving dim dimension tube rows caps
    buffer force signedForce point.val.1 map height solution jet
  have linear := transfer moving dim dimension tube rows caps buffer force signedForce kernel
    point.val.1 map height solution jet normal geometry alignment
  obtain ⟨tolerance, tolerancePos, compareAt⟩ := compareGraph moving dim dimension tube rows caps
    buffer force signedForce point.val.1 map height solution jet strict normal geometry alignment
  rw [image] at geometry equation linear compareAt
  obtain ⟨branch, value, cont, branchGraphs, order, radius, radiusPos, unique⟩ :=
    implicitGraph dim point.val.2 normal force point.val.1 geometry signedForce equation linear
      tolerance tolerancePos
  refine ⟨branch, value, cont, ?_, ?_⟩
  · filter_upwards [branchGraphs] with time witness
    obtain ⟨offset, smooth, small, solves, graphEq⟩ := witness
    exact (compareAt time (branch time) offset smooth small graphEq).mpr solves
  · have represented := capture dim gate upgrade point normal geometry.closed geometry.connected
      geometry.unit (max 2 order) (min tolerance radius) (lt_min tolerancePos radiusPos)
    have timeLimit : Tendsto (fun other : gate => other.val.1) (𝓝 point) (𝓝 point.val.1) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto
    filter_upwards [represented, timeLimit.eventually unique] with other witness uniqueAt
    obtain ⟨offset, smooth, small, graphEq⟩ := witness
    have fits := small.mono (le_max_left 2 order) (min_le_left tolerance radius)
    have solves := (compareAt other.val.1 other.val.2 offset smooth fits graphEq).mp other.property
    apply SetLike.coe_injective
    exact graphEq.trans (uniqueAt offset smooth
      (small.mono (le_max_right 2 order) (min_le_right tolerance radius)) solves)

end Cartan.Glue
