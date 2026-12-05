import Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors
import Cartan.Spec.folded_sharp_cayley_fitted_wall_weight_lower
import Cartan.Spec.folded_sharp_cayley_metric_wall_weight_entries
import Cartan.Spec.folded_sharp_cayley_height_hessian_regular_entries
import Cartan.Spec.folded_sharp_cayley_height_hessian_focal_entries
import Cartan.Spec.six_coordinate_weighted_quadratic_perturbation

namespace Cartan.Glue

theorem folded_sharp_prepared_cayley_compact_quadratic_errors :
    Cartan.Spec.folded_sharp_cayley_fitted_wall_weight_lower →
    Cartan.Spec.folded_sharp_cayley_metric_wall_weight_entries →
    Cartan.Spec.folded_sharp_cayley_height_hessian_regular_entries →
    Cartan.Spec.folded_sharp_cayley_height_hessian_focal_entries →
    Cartan.Spec.six_coordinate_weighted_quadratic_perturbation →
    Cartan.Spec.folded_sharp_prepared_cayley_compact_quadratic_errors := by
  intro lowerBound metricEntries regularEntries focalEntries compareForms
  intro moving dim dimension param buffer window compact error errorPos
  obtain ⟨lower, lowerPos, fittedLower⟩ := lowerBound moving dim dimension buffer window compact
  obtain ⟨tolerance, tolerancePos, compareAt⟩ := compareForms lower error lowerPos errorPos
  obtain ⟨cutoff, cutoffPos, estimates⟩ :=
    (metricEntries moving dim dimension buffer window compact tolerance tolerancePos).and
      ((regularEntries moving dim dimension buffer window compact tolerance tolerancePos).and
        (focalEntries moving dim dimension buffer window compact tolerance tolerancePos))
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready prepared fitted logq label amplitude inWindow inChamber small coord
  obtain ⟨metric, regular, focal⟩ := estimates rows force ready
  let scale : Cartan.Coords 6 := fun index => if index = 5 then Real.pi / 6 - label else 1
  have coercive : ∀ weights : Cartan.Coords 6, lower * (∑ index, (scale index * weights index) ^ 2) ≤
      Cartan.quadratic (fitted coord) weights := fittedLower logq label amplitude inWindow inChamber small
  have metricAt : ∀ row col, |fitted coord row col - prepared coord row col| ≤
      tolerance * |scale row * scale col| := metric logq label amplitude inWindow inChamber small
  let before := Cartan.FoldedSharpDistanceCharts.heightHessian fitted coord
  let after := Cartan.FoldedSharpDistanceCharts.heightHessian prepared coord
  have hessianAt : ∀ row col, |before row col - after row col| ≤ tolerance * |scale row * scale col| := by
    intro row col
    by_cases rowFocal : row = 5
    · exact focal logq label amplitude inWindow inChamber small row col (Or.inl rowFocal)
    by_cases colFocal : col = 5
    · exact focal logq label amplitude inWindow inChamber small row col (Or.inr colFocal)
    simpa only [scale, if_neg rowFocal, if_neg colFocal, one_mul, abs_one, mul_one] using
      regular logq label amplitude inWindow inChamber small row col rowFocal colFocal
  exact ⟨compareAt scale (fitted coord) (prepared coord) (fitted coord) (prepared coord) coercive metricAt metricAt,
    compareAt scale (fitted coord) (prepared coord) before after coercive metricAt hessianAt⟩

end Cartan.Glue
