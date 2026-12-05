import Cartan.Lib.EulerHolderTaylor
import Cartan.Lib.SchauderCutoffProduct
import Cartan.Glue.divergence_first_jet_interior_estimates

noncomputable section

namespace Cartan.EulerTaylorLinearAssembly

open EulerHolderTaylor Set

variable {Input : Type} [NormedAddCommGroup Input] [NormedSpace ℝ Input]
  {dim amb : ℕ} {base : Input}

theorem map_taylor {source : Set (Vec dim)} {target : Set (Vec amb)}
    (transfer : (Vec dim → ℝ) →ₗ[ℝ] (Vec amb → ℝ)) {factor : ℝ} (positive : 0 < factor)
    (control : ∀ {cap field}, Bound source cap field → Bound target (factor * cap) (transfer field))
    {field : Input → Vec dim → ℝ} (localBounds : HasTaylorBounds source field base) :
    HasTaylorBounds target (fun param => transfer (field param)) base := by
  obtain ⟨radius, constant, radiusPos, constantPos, derivative, values, linear, rest, variation⟩ := localBounds
  refine ⟨radius, factor * constant, radiusPos, mul_pos positive constantPos,
    fun param => transfer.comp (derivative param), ?_, ?_, ?_, ?_⟩
  · intro param inside
    obtain ⟨cap, estimate⟩ := values param inside
    exact ⟨_, control estimate⟩
  · intro param inside direction
    simpa only [LinearMap.comp_apply, mul_assoc] using control (linear param inside direction)
  · intro param inside other otherInside
    simpa only [LinearMap.comp_apply, map_sub, mul_assoc] using control (rest param inside other otherInside)
  · intro param inside other otherInside direction
    simpa only [LinearMap.comp_apply, map_sub, mul_assoc] using
      control (variation param inside other otherInside direction)

private theorem sum_scaled {Index : Type*} [Fintype Index] {constant : Index → ℝ}
    {scale : ℝ} (nonneg : 0 ≤ scale) {field : Index → Vec dim → ℝ}
    (controls : ∀ index, Bound univ (constant index * scale) (field index)) :
    Bound univ ((1 + ∑ index, constant index) * scale) (fun point => ∑ index, field index point) := by
  apply Glue.divergence_first_jet_holder_mono (SchauderCutoffProduct.finite_sum_bound controls)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) nonneg

theorem sum_taylor {Index : Type*} [Fintype Index] {field : Index → Input → Vec dim → ℝ}
    (each : ∀ index, HasTaylorBounds univ (field index) base) :
    HasTaylorBounds univ (fun param point => ∑ index, field index param point) base := by
  classical
  choose radius constant radiusPos constantPos derivative values linear rest variation using each
  have near := (isOpen_iInter_of_finite (fun index : Index => @Metric.isOpen_ball Input _ base (radius index))).mem_nhds
    (mem_iInter.mpr (fun index => Metric.mem_ball_self (radiusPos index)))
  obtain ⟨common, commonPos, contains⟩ := Metric.mem_nhds_iff.mp near
  have inside {param} (member : param ∈ Metric.ball base common) (index : Index) :=
    mem_iInter.mp (contains member) index
  have evalSum (param direction : Input) : (∑ index, derivative index param) direction =
      fun point => ∑ index, derivative index param direction point := by
    funext point
    simp only [LinearMap.sum_apply, Finset.sum_apply]
  have constantNonneg : 0 ≤ ∑ index, constant index := Finset.sum_nonneg fun index _ => (constantPos index).le
  refine ⟨common, 1 + ∑ index, constant index, commonPos, by linarith,
    fun param => ∑ index, derivative index param, ?_, ?_, ?_, ?_⟩
  · intro param member
    choose caps estimates using fun index => values index param (inside member index)
    exact ⟨_, SchauderCutoffProduct.finite_sum_bound estimates⟩
  · intro param member direction
    rw [evalSum]
    exact sum_scaled (norm_nonneg direction) (fun index => linear index param (inside member index) direction)
  · intro param member other otherMem
    simpa only [evalSum, Pi.sub_def, Finset.sum_sub_distrib] using
      sum_scaled (sq_nonneg ‖other - param‖) (fun index => rest index param (inside member index) other (inside otherMem index))
  · intro param member other otherMem direction
    have estimates (index : Index) := variation index param (inside member index) other (inside otherMem index) direction
    simp only [mul_assoc] at estimates
    simpa only [evalSum, Pi.sub_def, Finset.sum_sub_distrib, mul_assoc] using
      sum_scaled (mul_nonneg (norm_nonneg (other - param)) (norm_nonneg direction)) estimates

end Cartan.EulerTaylorLinearAssembly
