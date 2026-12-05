import Cartan.Defs
import Cartan.Lib.ReflectedAxialLift

namespace Cartan.Spec

/-- In each relevant dimension a single positive normalization converts the Gram area density of every embedded Euclidean patch into Hausdorff mass on every Borel subpiece. -/
def round_patch_hausdorff_area_formula : Prop :=
  ∀ (k : ℕ), ∃ normalization : ℝ, 0 < normalization ∧ ∀ (surface : Set (Cartan.Round.Space (k + 6))) (chart : Cartan.Round.Space (k + 4) → Cartan.Round.Space (k + 6)) (domain : Set (Cartan.Round.Space (k + 4))), Cartan.Round.ParametrizesOn surface chart domain → ∀ piece : Set (Cartan.Round.Space (k + 4)), MeasurableSet piece → piece ⊆ domain → MeasureTheory.Measure.hausdorffMeasure ((k : ℝ) + 4) (Set.image chart piece) = MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.volume piece) (fun base => ENNReal.ofReal (normalization * Cartan.Axial.areaElement chart base))

end Cartan.Spec
