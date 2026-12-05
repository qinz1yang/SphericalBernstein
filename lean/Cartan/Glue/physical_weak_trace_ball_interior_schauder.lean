import Cartan.Spec.physical_weak_trace_ball_interior_schauder
import Cartan.Spec.weak_trace_ball_mollified_data
import Cartan.Spec.weak_trace_ball_variational_replacements
import Cartan.Spec.weak_trace_ball_smooth_interior_rep
import Cartan.Spec.weak_trace_ball_smooth_l2_estimate
import Cartan.Spec.weak_trace_ball_compact_jet_limit
import Cartan.Spec.weak_trace_ball_finite_patching

namespace Cartan.Glue

theorem physical_weak_trace_ball_interior_schauder :
    Cartan.Spec.weak_trace_ball_mollified_data →
    Cartan.Spec.weak_trace_ball_variational_replacements →
    Cartan.Spec.weak_trace_ball_smooth_interior_rep →
    Cartan.Spec.weak_trace_ball_smooth_l2_estimate →
    Cartan.Spec.weak_trace_ball_compact_jet_limit →
    Cartan.Spec.weak_trace_ball_finite_patching →
    Cartan.Spec.physical_weak_trace_ball_interior_schauder := by
  intro mollify replace regularize estimate compactify patch dim dimension coeff load value derivative
    loadBound loadControl pair equation
  apply patch dim value derivative
  intro center inside
  obtain ⟨radius, lower, bound, data, radiusPos, lowerPos, contained, small, approximation⟩ :=
    mollify dim dimension coeff load loadBound loadControl center inside
  obtain ⟨values, derivatives, mass, weak, massBound, limit⟩ :=
    replace dim dimension coeff load value derivative center radius lower bound data radiusPos lowerPos
      contained small approximation pair equation
  choose fields classicalField represents using fun index =>
    regularize dim dimension center radius lower bound (data index) (values index) (derivatives index)
      radiusPos lowerPos (approximation.control index) (weak index)
  obtain ⟨constant, uniform⟩ := estimate dim dimension center radius lower bound mass radiusPos lowerPos
  have jet := fun index => uniform (data index) (fields index) (approximation.control index)
    (classicalField index) ((MeasureTheory.eLpNorm_congr_ae (represents index).1.symm).le.trans (massBound index))
  obtain ⟨field, fieldBound, jetBound, agrees⟩ := compactify dim center radius constant fields value
    derivative radiusPos jet (limit.of_representatives represents)
  exact ⟨radius / 4, field, fieldBound, by positivity, jetBound, agrees⟩

end Cartan.Glue
