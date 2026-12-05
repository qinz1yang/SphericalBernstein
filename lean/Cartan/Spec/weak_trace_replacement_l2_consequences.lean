import Cartan.Defs
import Cartan.Lib.WeakTraceBallDirichlet

namespace Cartan.Spec

/-- A real error bound tending to zero for a sequence of L² pairs gives strong convergence in each component and a single finite scalar mass bound valid at every index. -/
def weak_trace_replacement_l2_consequences : Prop :=
  ∀ (dim : ℕ) (domain : Set (Cartan.Vec dim)) (values : ℕ → Cartan.Vec dim → ℝ) (derivatives : ℕ → Cartan.Vec dim → Cartan.Vec dim) (value : Cartan.Vec dim → ℝ) (derivative : Cartan.Vec dim → Cartan.Vec dim) (error : ℕ → ℝ), MeasureTheory.MemLp value 2 (MeasureTheory.volume.restrict domain) → MeasureTheory.MemLp derivative 2 (MeasureTheory.volume.restrict domain) → (∀ index, MeasureTheory.MemLp (values index) 2 (MeasureTheory.volume.restrict domain)) → (∀ index, MeasureTheory.MemLp (derivatives index) 2 (MeasureTheory.volume.restrict domain)) → Filter.Tendsto error Filter.atTop (nhds 0) → (∀ index, Cartan.WeakTraceBallDirichlet.pairNorm domain (values index - value) (derivatives index - derivative) ≤ error index) → ∃ mass : ℝ, (∀ index, MeasureTheory.eLpNorm (values index) 2 (MeasureTheory.volume.restrict domain) ≤ ENNReal.ofReal mass) ∧ Cartan.WeakTraceBallApproximation.PairLimit domain values derivatives value derivative

end Cartan.Spec
