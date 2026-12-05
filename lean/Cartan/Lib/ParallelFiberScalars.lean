import Cartan.Lib.PhysicalDistanceMassForms

noncomputable section

open scoped BigOperators

namespace Cartan.ParallelFiber

open PhysicalDistanceMassForms

variable {size : ℕ} (curv : Fin size → ℝ)

def weight (height : ℝ) (idx : Fin size) : ℝ := 1 / parallelFactor curv height idx ^ 2

def rate (height : ℝ) (idx : Fin size) : ℝ :=
  (-Real.sin height - curv idx * Real.cos height) / parallelFactor curv height idx

def jac (height : ℝ) : ℝ := ∏ idx, parallelFactor curv height idx

def root (point : Jet size) : ℝ := Real.sqrt (1 + parallelSlopeSquare curv point)

theorem slope_eq (point : Jet size) : parallelSlopeSquare curv point =
    ∑ idx, weight curv point.1 idx * point.2 idx ^ 2 := by
  unfold parallelSlopeSquare weight
  apply Finset.sum_congr rfl
  intro idx _
  rw [div_pow]; ring

theorem potential_eq : fiberPotential curv = ∑ idx, (1 + curv idx ^ 2) := by
  simp [fiberPotential, Finset.sum_add_distrib]

theorem rate_identity {height : ℝ} {idx : Fin size} (hc : parallelFactor curv height idx ≠ 0) :
    1 + rate curv height idx ^ 2 = weight curv height idx * (1 + curv idx ^ 2) := by
  unfold rate weight
  field_simp [hc]
  unfold parallelFactor
  linear_combination (1 + curv idx ^ 2) * Real.sin_sq_add_cos_sq height

theorem rate_shift {height : ℝ} {idx : Fin size} (hc : parallelFactor curv height idx ≠ 0) :
    rate curv height idx + curv idx =
      -(Real.sin height / parallelFactor curv height idx) * (1 + curv idx ^ 2) := by
  unfold rate
  field_simp [hc]
  unfold parallelFactor
  ring

def moment {size : ℕ} (weights logSpeed base trial : Fin size → ℝ) : ℝ :=
  ∑ idx, weights idx * (base idx * trial idx - logSpeed idx * base idx ^ 2)

def correction {size : ℕ} (weights logSpeed base trial : Fin size → ℝ) (heightSpeed : ℝ) : ℝ :=
  ∑ idx, weights idx * ((heightSpeed ^ 2 + 3 * logSpeed idx ^ 2) * base idx ^ 2 -
    4 * logSpeed idx * base idx * trial idx)

end Cartan.ParallelFiber
