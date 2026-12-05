import Cartan.Spec.cartan_moving_forcing_quarter_trace_gradient
import Cartan.Spec.cartan_quarter_trace_numerator_jets
import Cartan.Spec.cartan_quarter_trace_divider_regular
import Cartan.Spec.cartan_quarter_frozen_trace_ellipse
import Cartan.Spec.cartan_quarter_frozen_trace_real_comparison
import Cartan.Spec.cartan_quarter_trace_nodal_roots
import Cartan.Spec.cartan_quarter_trace_lobatto_sampling

namespace Cartan.Glue

open Cartan.QuarterFrozenTrace

theorem cartan_moving_forcing_quarter_trace_gradient :
    Cartan.Spec.cartan_quarter_trace_numerator_jets →
    Cartan.Spec.cartan_quarter_trace_divider_regular →
    Cartan.Spec.cartan_quarter_frozen_trace_ellipse →
    Cartan.Spec.cartan_quarter_frozen_trace_real_comparison →
    Cartan.Spec.cartan_quarter_trace_nodal_roots →
    Cartan.Spec.cartan_quarter_trace_lobatto_sampling →
    Cartan.Spec.cartan_moving_forcing_quarter_trace_gradient := by
  intro jets dividerRegular ellipse comparison roots sampling
  intro moving sites _ nodes _ _ envelope chart target htarget
  refine ⟨1 / 2 ^ 37, 1 / 2 ^ 11, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro radial angularSq hpoint
  obtain ⟨scalarEllipse, gradientEllipse⟩ :=
    ellipse jets dividerRegular moving sites.1 chart envelope target htarget radial angularSq hpoint
  obtain ⟨⟨scalarTarget, gradientTarget⟩, atSample⟩ :=
    comparison jets dividerRegular moving sites.1 chart envelope target htarget radial angularSq hpoint
  have atNode (index : Fin 129) :
      ‖scalarCurve moving target radial angularSq (node index : ℂ)‖ ≤ 32 / 2 ^ 43 ∧
      ‖gradientCurve moving target radial angularSq (node index : ℂ)‖ ≤
        32 / 2 ^ 17 + 49152 / 2 ^ 32 := by
    obtain ⟨scalarBound, gradientBound⟩ := atSample (node index) (node_mem_quarter index)
    obtain ⟨valueRoot, strippedRoot, gradientRoot⟩ := roots moving nodes index radial angularSq hpoint
    constructor
    · linarith only [scalarBound, valueRoot]
    · linarith only [gradientBound, gradientRoot, strippedRoot]
  rw [scalarTarget, gradientTarget]
  constructor
  · exact (sampling ℂ (scalarCurve moving target radial angularSq) (2 ^ 49) (32 / 2 ^ 43)
      scalarEllipse (fun index => (atNode index).1) target htarget).trans (by norm_num)
  · exact (sampling (EuclideanSpace ℂ (Fin 2)) (gradientCurve moving target radial angularSq)
      (2 ^ 65) (32 / 2 ^ 17 + 49152 / 2 ^ 32) gradientEllipse
      (fun index => (atNode index).2) target htarget).trans (by norm_num)

end Cartan.Glue
