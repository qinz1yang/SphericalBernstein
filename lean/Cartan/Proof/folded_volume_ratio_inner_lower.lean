import Cartan.Spec.folded_volume_ratio_inner_lower
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.PhysicalParallelGateEstimates

namespace Cartan.Proof

open Folded FoldedChamberHessianFiber PhysicalDistanceMassForms

theorem folded_volume_ratio_inner_lower : Cartan.Spec.folded_volume_ratio_inner_lower := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff, positive, coefficients⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients
    moving dim dimension tube cylinder 1 (by norm_num)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready logq label angle regular small
  let fiber := dataAt (sectionSlice (roundSection moving rows)) param logq label
  have budget : fiber.WithinBudget := (coefficients rows force ready).2.2.2 logq label regular
  have potential : fiberPotential fiber.curv ≤ 4393 := by
    change 4 + (∑ index, fiber.curv index ^ 2) ≤ 4393
    linarith only [budget.1]
  have short : |angle| ≤ 1 / 320000 := small.le.trans (by norm_num)
  change 1 / 2 ≤ ∏ index, parallelFactor fiber.curv angle index
  calc
    (1 / 2 : ℝ) ≤ ∏ _ : Fin 4, (999 / 1000 : ℝ) := by norm_num
    _ ≤ ∏ index, parallelFactor fiber.curv angle index :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num)
        (fun index _ => (PhysicalParallelGateEstimates.factor_bounds potential short index).1)

end Cartan.Proof
