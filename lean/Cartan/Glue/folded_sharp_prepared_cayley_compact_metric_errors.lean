import Cartan.Spec.folded_sharp_prepared_cayley_compact_metric_errors
import Cartan.Spec.folded_sharp_prepared_cayley_compact_scalar_errors
import Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors

namespace Cartan.Glue

theorem folded_sharp_prepared_cayley_compact_metric_errors :
    Cartan.Spec.folded_sharp_prepared_cayley_compact_scalar_errors →
    Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors →
    Cartan.Spec.folded_sharp_prepared_cayley_compact_metric_errors := by
  intro scalar quadratic moving dim dimension param tube window windowCompact error errorPositive
  obtain ⟨cutoff, cutoffPositive, ready⟩ :=
    (scalar moving dim dimension tube window windowCompact error errorPositive).and
      (quadratic moving dim dimension tube window windowCompact error errorPositive)
  refine ⟨cutoff, cutoffPositive, ?_⟩
  intro rows force prepared
  obtain ⟨scalarReady, quadraticReady⟩ := ready rows force prepared
  intro preparedMetric fittedMetric logq label amplitude logqWindow labelInterior amplitudeSmall
  obtain ⟨inverseError, thirdError⟩ :=
    scalarReady logq label amplitude logqWindow labelInterior amplitudeSmall
  obtain ⟨quadraticError, hessianError⟩ :=
    quadraticReady logq label amplitude logqWindow labelInterior amplitudeSmall
  exact ⟨inverseError, thirdError, fun weights =>
    ⟨quadraticError weights, hessianError weights⟩⟩

end Cartan.Glue
