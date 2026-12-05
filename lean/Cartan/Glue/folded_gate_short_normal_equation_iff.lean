import Cartan.Spec.folded_gate_short_normal_equation_iff
import Cartan.Spec.round_short_graph_embedding_and_signed_symmetry
import Cartan.Spec.folded_normal_binding_angular_sheet
import Cartan.Spec.folded_normal_outer_angular_sheet
import Cartan.Spec.folded_normal_overlap_angular_presentation
import Cartan.Spec.folded_short_graph_meridian_ray_orientation
import Cartan.Spec.folded_oriented_angular_sheet_trace_iff
import Cartan.Proof.round_normal_graph_tube_and_operator
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.FoldedEndpointSignedGraph

namespace Cartan.Glue

open Set Folded SharpContinuation FoldedGateNormalChart FoldedShortAngularCover

theorem folded_gate_short_normal_equation_iff :
    Cartan.Spec.round_short_graph_embedding_and_signed_symmetry →
    Cartan.Spec.folded_normal_binding_angular_sheet →
    Cartan.Spec.folded_normal_outer_angular_sheet →
    Cartan.Spec.folded_normal_overlap_angular_presentation →
    Cartan.Spec.folded_short_graph_meridian_ray_orientation →
    Cartan.Spec.folded_oriented_angular_sheet_trace_iff →
    Cartan.Spec.folded_gate_short_normal_equation_iff := by
  intro shortGraph binding outer overlap orient traceTest moving dim dimBound param tube rows caps
    sectionMap buffer force forceSigned time map height solution closed improved normal hypersurface aligned
  let base := range map
  have baseData : Presentation dim sectionMap base height :=
    ⟨solution.image.symm, solution.continuousHeight, solution.smoothHeight, solution.odd, closed⟩
  obtain ⟨width, widthPos, coordinates, ambient, _⟩ := Proof.round_normal_graph_tube_and_operator
    (dim + 4) (by omega) base normal hypersurface.closed hypersurface.unit
  obtain ⟨cut, cutPos, innerRad, innerPos, innerSheet⟩ := binding moving dim dimBound tube rows caps
    buffer base height normal baseData improved hypersurface
  obtain ⟨outerRad, outerPos, outerSheet⟩ := outer moving dim dimBound tube rows caps buffer base
    height normal baseData improved hypersurface cut cutPos
  obtain ⟨signRad, signPos, oriented⟩ := orient moving dim dimBound tube rows caps buffer base
    height normal baseData hypersurface aligned
  let radius := min (min width innerRad) (min outerRad signRad)
  refine ⟨radius, lt_min (lt_min widthPos innerPos) (lt_min outerPos signPos), ?_⟩
  intro next candidate offset smooth small candidateEq
  let image := Round.graph base normal offset
  have forInner : radius ≤ min width innerRad := min_le_left ..
  have forOuter : radius ≤ min outerRad signRad := min_le_right ..
  have short (foot) (member : foot ∈ Round.inSpace base) : |offset foot| < width := by
    have bound := (small 0 (by decide) foot member).trans_le (forInner.trans (min_le_left ..))
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using bound
  obtain ⟨embedded, parity⟩ := shortGraph dim map normal solution.embedding hypersurface width
    coordinates ambient offset smooth short
  have compare (angle : Field ℝ) (presented : Presentation dim sectionMap image angle)
      (signed : SignedOn dim base offset) :=
    traceTest moving dim dimBound tube rows caps buffer base normal hypersurface width coordinates
      offset angle smooth short signed presented
      (oriented offset angle smooth (small.mono le_rfl (forOuter.trans (min_le_right ..))) presented)
      force forceSigned next
  constructor
  · rintro ⟨witness, angle, solved, jet, witnessEq⟩
    have presented : Presentation dim sectionMap image angle :=
      ⟨solved.image.symm.trans (witnessEq.trans candidateEq), solved.continuousHeight,
        solved.smoothHeight, solved.odd, jet⟩
    have symmetry : invariant image ∧ sigma '' image = image := by
      rw [← presented.image]
      exact ⟨FoldedEndpointOrbitClosure.invariant_closure dim _,
        FoldedEndpointOrbitClosure.reflection_closure dim _
          (FoldedEndpointSignedGraph.graph_reflect moving rows param solved.odd)⟩
    exact (compare angle presented (parity.mpr symmetry)).mp solved.trace
  · intro equation
    have symmetry := parity.mp equation.1
    obtain ⟨innerHeight, innerData⟩ := innerSheet offset smooth
      (small.mono le_rfl (forInner.trans (min_le_right ..))) symmetry
    obtain ⟨outerHeight, outerData⟩ := outerSheet offset smooth
      (small.mono le_rfl (forOuter.trans (min_le_left ..))) symmetry
    obtain ⟨angle, presented⟩ := overlap moving dim dimBound tube rows caps buffer image cut cutPos
      innerHeight outerHeight innerData outerData
    obtain ⟨graphMap, graphEmbedding, graphEq⟩ := embedded
    exact ⟨graphMap, angle, ⟨graphEmbedding, graphEq.trans presented.image.symm,
      presented.continuousHeight, presented.smoothHeight, presented.odd,
      (compare angle presented equation.1).mpr equation⟩, presented.jet, graphEq.trans candidateEq.symm⟩

end Cartan.Glue
