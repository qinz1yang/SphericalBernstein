import Cartan.Lib.FoldedTubeVolumeJets
import Cartan.Lib.FoldedTubeMetricRank

noncomputable section

open Set Function Filter Matrix
open scoped Topology InnerProductSpace

namespace Cartan.FoldedTubeMeridianDualControl

open BindingCayleyColumns FoldedTubeVolumeJets

def spatial (points : Field (Vec 3)) (coord : Coords 6) := parallelSlice points (coord 0) (coord 1) (coord 2)

def projection : Vec 6 →L[ℝ] Vec 3 := insertMeridian.adjoint

theorem projection_insert (vec : Vec 3) : projection (insertMeridian vec) = vec := by
  apply ext_inner_right ℝ
  intro other
  rw [projection, ContinuousLinearMap.adjoint_inner_left, inner_insert]

theorem projection_le (vec : Vec 6) : ‖projection vec‖ ≤ ‖vec‖ := by
  have preserve (other : Vec 3) : ‖insertMeridian other‖ = ‖other‖ := by
    have eq := inner_insert other other
    simp only [real_inner_self_eq_norm_sq] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq
  have pair : ‖projection vec‖ ^ 2 = ⟪vec, insertMeridian (projection vec)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact ContinuousLinearMap.adjoint_inner_left insertMeridian (projection vec) vec
  have bound := real_inner_le_norm vec (insertMeridian (projection vec))
  rw [← pair, preserve] at bound
  by_cases zero : projection vec = 0
  · simp [zero]
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using bound) (norm_pos_iff.mpr zero)

theorem coordinate_eq {size : ℕ} {Value : Type*} [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {field : Coords size → Value} {coord : Coords size} (diff : DifferentiableAt ℝ field coord) (index : Fin size) :
    coordinateDeriv field coord index = fderiv ℝ field coord (Pi.single index 1) := by
  have atUpdate : HasFDerivAt field (fderiv ℝ field coord) (update coord index (coord index)) := by
    simpa only [update_eq_self] using diff.hasFDerivAt
  exact (atUpdate.comp_hasDerivAt _ (hasDerivAt_update coord index (coord index))).deriv

theorem differential_sum {size : ℕ} {Value : Type*} [NormedAddCommGroup Value] [NormedSpace ℝ Value]
    {field : Coords size → Value} {coord : Coords size} (diff : DifferentiableAt ℝ field coord) (vec : Coords size) :
    ∑ index, vec index • coordinateDeriv field coord index = fderiv ℝ field coord vec := by
  simp_rw [coordinate_eq diff, ← map_smul, ← map_sum]
  congr 1
  ext slot
  simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]

theorem spatial_column {points : Field (Vec 3)} {time label height : ℝ}
    (diff : DifferentiableAt ℝ (spatial points) (center time label height)) (index : Fin 6) :
    projection (coordinateDeriv (tubeChart points) (center time label height) index) =
      coordinateDeriv (spatial points) (center time label height) index := by
  let coord := center time label height
  refine Fin.addCases (m := 3) (n := 3) (fun idx => ?_) (fun idx => ?_) index
  · let slot := idx.castAdd 3
    have onLine (arg : ℝ) : tubeChart points (update coord slot arg) = insertMeridian (spatial points (update coord slot arg)) := by
      have fixed : update coord slot arg = center ((update coord slot arg) 0) ((update coord slot arg) 1) ((update coord slot arg) 2) := by
        funext col
        fin_cases idx <;> fin_cases col <;> rfl
      rw [fixed]
      exact chart_center ..
    have atUpdate : HasFDerivAt (spatial points) (fderiv ℝ (spatial points) coord) (update coord slot (coord slot)) := by
      simpa only [update_eq_self] using diff.hasFDerivAt
    have line := atUpdate.comp_hasDerivAt _ (hasDerivAt_update coord slot (coord slot))
    change projection (deriv (fun arg => tubeChart points (update coord slot arg)) (coord slot)) = _
    simp_rw [onLine]
    have chain := (insertMeridian.hasFDerivAt.comp_hasDerivAt _ line).deriv
    simp only [comp_def] at chain
    rw [chain, projection_insert, coordinate_eq diff]
  · have zero : projection (coordinateDeriv (tubeChart points) coord (idx.natAdd 3)) = 0 := by
      apply ext_inner_right ℝ
      intro other
      rw [projection, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact orbit_orthogonal ..
    rw [zero]
    change 0 = deriv (fun arg => spatial points (update coord (idx.natAdd 3) arg)) (coord (idx.natAdd 3))
    have constLine : (fun arg => spatial points (update coord (idx.natAdd 3) arg)) = fun _ : ℝ => spatial points coord := by
      funext arg
      fin_cases idx <;> rfl
    rw [constLine, deriv_const]

theorem inverse_length_bound {size : ℕ} {metric : SqMat size} {covector : Coords size} {bound : ℝ}
    (positive : 0 ≤ bound) (test : ∀ vec, |covector ⬝ᵥ vec| ≤ bound * √(quadratic metric vec)) :
    √(quadratic metric⁻¹ covector) ≤ bound := by
  by_cases reg : IsUnit metric.det
  · let raised := metric⁻¹ *ᵥ covector
    have solve : metric *ᵥ raised = covector := by
      change metric *ᵥ (metric⁻¹ *ᵥ covector) = covector
      rw [mulVec_mulVec, mul_nonsing_inv _ reg, one_mulVec]
    have eqn : quadratic metric raised = quadratic metric⁻¹ covector := by rw [quadratic, solve, dotProduct_comm]; rfl
    have estimate := test raised
    rw [eqn] at estimate
    let value := quadratic metric⁻¹ covector
    change |value| ≤ bound * √value at estimate
    change √value ≤ bound
    by_cases pos : 0 < value
    · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pos)
      calc
        √value * √value = value := Real.mul_self_sqrt pos.le
        _ ≤ |value| := le_abs_self _
        _ ≤ _ := estimate
    · simpa only [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt pos)] using positive
  · rw [nonsing_inv_apply_not_isUnit _ reg]
    simpa [quadratic] using positive

theorem of_directional_bound {points : Field (Vec 3)} {param time label height bound : ℝ}
    {field : Coords 6 → ℝ} (positive : 0 ≤ bound)
    (smooth : DifferentiableAt ℝ field (center time label height))
    (angular : DifferentiableAt ℝ (spatial points) (center time label height))
    (estimate : ∀ vec, ‖fderiv ℝ field (center time label height) vec‖ ≤ bound *
      max |(timeRate param time)⁻¹ * vec 0| ‖fderiv ℝ (spatial points) (center time label height) vec‖) :
    jetLength points param (center time label height) (coordinateDeriv field (center time label height)) ≤ bound := by
  let coord := center time label height
  apply inverse_length_bound positive
  intro vec
  let total := ∑ index, vec index • coordinateDeriv (tubeChart points) coord index
  have projected : projection total = fderiv ℝ (spatial points) coord vec := by
    simp only [total, map_sum, map_smul, coord, spatial_column angular, differential_sum angular]
  have pairs : (coordinateDeriv field coord) ⬝ᵥ vec = fderiv ℝ field coord vec := by
    simpa only [dotProduct, smul_eq_mul, mul_comm] using differential_sum smooth vec
  rw [pairs, FoldedTubeMetricRank.quadratic_tubeMetric]
  change |fderiv ℝ field coord vec| ≤ bound * √(‖total‖ ^ 2 + ((timeRate param time)⁻¹ * vec 0) ^ 2)
  apply (estimate vec).trans
  apply mul_le_mul_of_nonneg_left _ positive
  apply max_le
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    linarith only [sq_nonneg ‖total‖]
  · rw [← projected]
    exact (projection_le total).trans (Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg ((timeRate param time)⁻¹ * vec 0)]))

end Cartan.FoldedTubeMeridianDualControl
