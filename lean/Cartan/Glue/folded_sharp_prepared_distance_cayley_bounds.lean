import Cartan.Spec.folded_sharp_prepared_distance_cayley_bounds
import Cartan.Spec.folded_sharp_prepared_cayley_regular_rank
import Cartan.Spec.folded_sharp_prepared_cayley_cap_metric_germs
import Cartan.Spec.folded_sharp_prepared_cayley_compact_metric_errors
import Cartan.Spec.folded_sharp_cayley_bounds_of_metric_germ_or_error
import Cartan.Spec.folded_sharp_cayley_tensor_bounds_reflection

namespace Cartan.Glue

theorem folded_sharp_prepared_distance_cayley_bounds :
    Cartan.Spec.folded_sharp_prepared_cayley_regular_rank →
    Cartan.Spec.folded_sharp_prepared_cayley_cap_metric_germs →
    Cartan.Spec.folded_sharp_prepared_cayley_compact_metric_errors →
    Cartan.Spec.folded_sharp_cayley_bounds_of_metric_germ_or_error →
    Cartan.Spec.folded_sharp_cayley_tensor_bounds_reflection →
    Cartan.Spec.folded_sharp_prepared_distance_cayley_bounds := by
  intro rank caps compact transfer reflect moving dim dimLarge param tube fittedBounds
  obtain ⟨window, windowCompact, capFine⟩ := caps moving dim dimLarge tube
  have rankFine := rank moving dim dimLarge tube
  have compactFine := compact moving dim dimLarge tube window windowCompact (1 / 2000) (by norm_num)
  obtain ⟨cutoff, positive, ready⟩ := rankFine.and (capFine.and compactFine)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared
  obtain ⟨rankAt, capAt, compactAt⟩ := ready rows force prepared
  let points := Cartan.Folded.sectionSlice (Cartan.Folded.roundSection moving rows)
  let metric := Cartan.tubeMetric points param
  have positiveBounds (logq label amplitude : ℝ) (inside : label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6))
      (small : |amplitude| < 1 / 2 ^ 22) :
      Cartan.FoldedSharpDistanceCharts.BoundsAt metric ![logq, label, amplitude, 0, 0, 0]
        (1301 / 1000) (1201 / 100) 1537 := by
    have signed : |label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) := by rwa [abs_of_pos inside.1]
    apply transfer _ _ _ (fittedBounds logq label amplitude inside small.le) _
      (rankAt logq label amplitude signed small).2
    by_cases member : logq ∈ window
    · exact Or.inr (compactAt logq label amplitude member inside small)
    · exact Or.inl (capAt logq label amplitude member inside small)
  dsimp only
  intro logq label amplitude inside small
  obtain ⟨smooth, posDef⟩ := rankAt logq label amplitude inside small
  refine ⟨smooth, posDef, ?_⟩
  by_cases nonnegative : 0 ≤ label
  · exact positiveBounds logq label amplitude (by simpa only [abs_of_nonneg nonnegative] using inside) small
  · have negInside : -label ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) := by
      simpa only [abs_of_neg (lt_of_not_ge nonnegative)] using inside
    have negSigned : |-label| ∈ Set.Ioo (0 : ℝ) (Real.pi / 6) := by simpa only [abs_neg] using inside
    have negSmall : |-amplitude| < 1 / 2 ^ 22 := by simpa only [abs_neg] using small
    simpa only [neg_neg] using reflect moving rows param logq (-label) (-amplitude)
      (1301 / 1000) (1201 / 100) 1537 negInside (rankAt logq (-label) (-amplitude) negSigned negSmall).2
      (positiveBounds logq (-label) (-amplitude) negInside negSmall)

end Cartan.Glue
