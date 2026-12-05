import Cartan.Spec.weak_trace_ball_smooth_interior_rep
import Cartan.Lib.WeakTraceInteriorBootstrap
import Cartan.Lib.WeakTraceInteriorCoefficients
import Cartan.Lib.WeakTraceInteriorRecovery
import Cartan.Lib.WeakTraceInteriorVariational

namespace Cartan.Proof

theorem weak_trace_ball_smooth_interior_rep : Cartan.Spec.weak_trace_ball_smooth_interior_rep := by
  intro dim dimension center radius lower bound data value derivative _ lowerPos control weak
  letI : NeZero dim := ⟨by omega⟩
  obtain ⟨coeff, action, extension⟩ := WeakTraceInteriorCoefficients.normalized_on_ball lowerPos control
  have variational := WeakTraceInteriorVariational.scaled_tests weak lower⁻¹ coeff action
  obtain ⟨field, smooth, equal⟩ := WeakTraceInteriorBootstrap.exists_scalar_rep Metric.isOpen_ball coeff
    (WeakTraceInteriorVariational.witness weak)
    ((contDiff_const (c := lower⁻¹)).mul data.loadSmooth)
    ((contDiff_const (c := lower⁻¹)).mul data.potentialSmooth) variational extension
  exact ⟨field, WeakTraceInteriorRecovery.classical_and_represents_of_scalar_rep Metric.isOpen_ball weak smooth equal⟩

end Cartan.Proof
