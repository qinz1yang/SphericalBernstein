import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace Cartan.TraceRegularity
namespace Analysis
namespace Sobolev
namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem Euclidean.wkpNorm_zero_le_wkpNorm
    {d : ℕ} {k : ℕ} {p : ℝ≥0∞} {u : EuclideanSpace ℝ (Fin d) → ℝ}
      {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    eLpNorm u p (MeasureTheory.volume.restrict Ω) ≤
      Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  let innerSum : ℕ → ℝ≥0∞ := fun j =>
    ∑ α : Fin j → Fin d,
      eLpNorm
        (Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.iterWeakPartial
          (d := d) p j α u Ω) p (MeasureTheory.volume.restrict Ω)
  have hWkp : Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm (d := d) k p u
    Ω =
      ∑ j ∈ Finset.range (k + 1), innerSum j :=
    Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.wkpNorm_eq_sum k p u Ω
  have h_inner0 : innerSum 0 = eLpNorm u p (MeasureTheory.volume.restrict Ω) := by
    simp only [innerSum]
    have hUniq : ∀ α : Fin 0 → Fin d, α = (fun i : Fin 0 => i.elim0) := fun α => by
      funext i; exact i.elim0
    have : Unique (Fin 0 → Fin d) :=
      { default := fun i : Fin 0 => i.elim0
        uniq := fun α => (hUniq α).symm ▸ rfl }
    rw [Fintype.sum_unique
          (f := fun α : Fin 0 → Fin d =>
            eLpNorm (Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.iterWeakPartial
              (d := d) p 0 α u Ω) p (MeasureTheory.volume.restrict Ω))]
    simp [Cartan.TraceRegularity.Analysis.Sobolev.Euclidean.iterWeakPartial_zero]
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := by
    rw [Finset.mem_range]; omega
  have h_le : innerSum 0 ≤ ∑ j ∈ Finset.range (k + 1), innerSum j :=
    Finset.single_le_sum (f := innerSum) (fun _ _ => bot_le) h0
  rw [hWkp]
  rw [← h_inner0]
  exact h_le

variable {u : M → ℝ}

end Chart
end Sobolev
end Analysis
end Cartan.TraceRegularity
