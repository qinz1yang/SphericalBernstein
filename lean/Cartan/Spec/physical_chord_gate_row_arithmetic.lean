import Cartan.Defs
import Cartan.Lib.PhysicalChordGauge

namespace Cartan.Spec

/-- At times 1/3400 and 1/700, with later time 1/5, the two numerical rows bound the squared Gaussian estimate by the square of 49/100000. -/
def physical_chord_gate_row_arithmetic : Prop :=
  ∀ (k : ℕ) (mass area : ℝ), (k = 4 ∨ k = 6) → mass ≤ (90 * ((if k = 4 then 4 else 3) / 10 ^ 12 : ℝ)) ^ 2 → area ≤ Cartan.PhysicalChordGauge.areaCap k → 0 < Cartan.PhysicalChordGauge.sampleTime k ∧ Cartan.PhysicalChordGauge.sampleTime k ≤ 1 / 5 ∧ Cartan.PhysicalChordGauge.envelope (Cartan.PhysicalChordGauge.halfDim k) (Cartan.PhysicalChordGauge.reaction k) (Cartan.PhysicalChordGauge.drift k) (Cartan.PhysicalChordGauge.curvatureCap k) (Cartan.PhysicalChordGauge.sampleTime k) (1 / 5) (Cartan.PhysicalChordGauge.traceCap k) mass area ≤ (49 / 100000 : ℝ) ^ 2

end Cartan.Spec
