import Cartan.Spec.weak_trace_ball_smooth_interior_rep
import Cartan.Spec.weak_trace_elliptic_quotient_bound
import Cartan.Spec.weak_trace_quotients_give_weak_partials
import Cartan.Spec.weak_trace_differentiated_principal_source
import Cartan.Spec.weak_trace_compact_ball_sobolev_embedding
import Cartan.Spec.weak_trace_smooth_patch_finite_orders
import Cartan.Spec.weak_trace_smooth_ae_classical_equation

open MeasureTheory Cartan.OrderedWeakDerivatives

namespace Cartan.Glue

theorem weak_trace_ball_smooth_interior_rep :
    Cartan.Spec.weak_trace_elliptic_quotient_bound →
    Cartan.Spec.weak_trace_quotients_give_weak_partials →
    Cartan.Spec.weak_trace_differentiated_principal_source →
    Cartan.Spec.weak_trace_compact_ball_sobolev_embedding →
    Cartan.Spec.weak_trace_smooth_patch_finite_orders →
    Cartan.Spec.weak_trace_smooth_ae_classical_equation →
    Cartan.Spec.weak_trace_ball_smooth_interior_rep := by
  intro estimate differentiate commute embed patch identify dim _ center radius lower bound data
    value derivative _ lowerPos control weak
  let domain := Metric.ball center radius
  have domainOpen : IsOpen domain := Metric.isOpen_ball
  have start : HasL2Derivative domain value [] value := by
    exact ⟨fun compactSet _ inside => weak.valueMemLp.mono_measure (Measure.restrict_mono inside le_rfl),
      Filter.EventuallyEq.rfl⟩
  have first (direction : Fin dim) :
      HasL2Derivative domain value [direction] (fun point => derivative point direction) := by
    refine ⟨?_, value, start, weak.weakGradient direction⟩
    intro compactSet _ inside
    exact (EuclideanSpace.proj (𝕜 := ℝ) direction).comp_memLp'
      (weak.derivativeMemLp.mono_measure (Measure.restrict_mono inside le_rfl))
  have through (order : ℕ) : ∀ indices : List (Fin dim), indices.length ≤ order →
      ∃ field, HasL2Derivative domain value indices field := by
    induction order with
    | zero =>
      intro indices size
      cases indices with
      | nil => exact ⟨value, start⟩
      | cons head tail => simp at size
    | succ order previous =>
      intro indices size
      cases indices with
      | nil => exact ⟨value, start⟩
      | cons outer rest =>
        cases rest with
        | nil => exact ⟨_, first outer⟩
        | cons innerDir tail =>
          simp only [List.length_cons] at size
          obtain ⟨field, fieldGrad, source, tailDerivative, equation⟩ :=
            commute dim domain data value derivative domainOpen weak tail
              (fun word fits => previous word (by omega))
          have quotients := estimate dim domain data.principal lower field fieldGrad source domainOpen
            control.principal.regular lowerPos control.elliptic equation innerDir
          obtain ⟨result, resultL2, resultPartial⟩ := differentiate dim domain _ domainOpen
            (equation.componentL2 innerDir) quotients outer
          exact ⟨result, resultL2, _, ⟨equation.componentL2 innerDir, field, tailDerivative,
            equation.weakGradient innerDir⟩, resultPartial⟩
  obtain ⟨field, smooth, represents⟩ := patch dim domain value domainOpen (by
    intro localCenter localRadius radiusPos inside order
    exact embed dim domain value localCenter localRadius order (order + dim + 1)
      domainOpen radiusPos inside (by omega) (through _))
  obtain ⟨gradientEq, pointwise⟩ := identify dim domain data value derivative field domainOpen weak
    smooth represents
  exact ⟨field, ⟨smooth, pointwise⟩, represents, gradientEq⟩

end Cartan.Glue
