import Cartan.Lib.SphereBoxAreaJets
import Cartan.Lib.AngularResidualGramRate

noncomputable section

open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.SphereBoxAreaJets

open OffBindingGraphBoxes

variable {dim : ℕ} (box : SphereBox dim) {jet : BoxJet dim}

theorem flux_coordinate (mem : inside (site jet)) (index : Fin (dim + 4)) :
    flux box jet index = density box jet * along box jet index := by
  let changeSlope (time : ℝ) : BoxJet dim := (jet.1, jet.2.1, jet.2.2 + time • Round.axis index)
  have initial : changeSlope 0 = jet := by simp [changeSlope]
  let column := tangent box jet
  let velocity := vertical box (site jet)
  let speed (other : Fin (dim + 4)) := if index = other then velocity else 0
  have columnDeriv (other : Fin (dim + 4)) : HasDerivAt (fun time => tangent box (changeSlope time) other) (speed other) 0 := by
    have lin : HasDerivAt (fun time : ℝ => column other + time • speed other) (speed other) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (speed other)).const_add (column other)
    convert lin using 1
    funext time
    change fderiv ℝ box.place (site jet) (Round.axis other, (jet.2.2 + time • Round.axis index) other) =
      fderiv ℝ box.place (site jet) (Round.axis other, jet.2.2 other) + time • speed other
    by_cases hit : index = other
    · subst other
      simp only [speed, ite_true, velocity, vertical, ← map_smul, ← map_add]
      congr 1
      ext <;> simp [Round.axis, PiLp.single_apply]
    · simp [speed, hit, Round.axis]
  let mixed : Round.Square (dim + 4) := fun row col => ⟪speed row, column col⟫_ℝ
  let metric := gram box jet
  have entries (row col) : HasDerivAt (fun time => gram box (changeSlope time) row col)
      ((mixedᵀ + mixed) row col) 0 := by
    change HasDerivAt (fun time => ⟪tangent box (changeSlope time) row, tangent box (changeSlope time) col⟫_ℝ)
      (⟪speed col, tangent box jet row⟫_ℝ + ⟪speed row, tangent box jet col⟫_ℝ) 0
    simpa only [initial, real_inner_comm (tangent box jet row) (speed col)]
      using (columnDeriv row).inner ℝ (columnDeriv col)
  have metricPos := (gram_positive box mem).det_pos
  have detDeriv := AngularResidualGramRate.hasDerivAt_det (matrix := fun time => gram box (changeSlope time))
    entries (by rw [initial]; exact metricPos.ne'.isUnit)
  rw [initial] at detDeriv
  have symmetric : metricᵀ = metric := by
    ext row col
    exact real_inner_comm (column row) (column col)
  have trace₁ : (metric⁻¹ * mixedᵀ).trace = (metric⁻¹ * mixed).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, symmetric, Matrix.trace_mul_comm]
  have trace₂ : (metric⁻¹ * mixed).trace = along box jet index := by
    have inverse_symm : metric⁻¹ᵀ = metric⁻¹ := by rw [Matrix.transpose_nonsing_inv, symmetric]
    have entrySymm (row col) : metric⁻¹ row col = metric⁻¹ col row := congrArg (fun mat : Round.Square _ => mat col row) inverse_symm
    change (∑ row, ∑ col, metric⁻¹ row col * ⟪speed col, column row⟫_ℝ) =
      ∑ row, metric⁻¹ index row * ⟪column row, velocity⟫_ℝ
    apply Finset.sum_congr rfl
    intro row _
    rw [Finset.sum_eq_single index]
    · simp only [speed, ite_true, entrySymm row index, real_inner_comm velocity (column row)]
    · intro col _ ne
      simp [speed, Ne.symm ne]
    · simp
  have areaDeriv : HasDerivAt (fun time => density box (changeSlope time)) (density box jet * along box jet index) 0 := by
    apply (detDeriv.sqrt (by rw [initial]; exact metricPos.ne')).congr_deriv
    change metric.det * (metric⁻¹ * (mixedᵀ + mixed)).trace / (2 * √(gram box (changeSlope 0)).det) = _
    rw [initial, Matrix.mul_add, Matrix.trace_add, trace₁, trace₂]
    change metric.det * (_ + _) / (2 * √metric.det) = √metric.det * _
    apply (div_eq_iff (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr metricPos).ne')).mpr
    linear_combination -(2 * along box jet index) * Real.sq_sqrt metricPos.le
  let field := fun slope : Base dim => density box (jet.1, jet.2.1, slope)
  have field_eq : field = TransverseSlopeGramHessian.area (frame box (site jet)) :=
    funext fun _ => density_frame box _
  have smooth : ContDiffAt ℝ ∞ field jet.2.2 := by
    rw [field_eq]
    exact (TransverseSlopeGramHessian.smooth_area (frame_rank box mem) jet.2.2).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have rate := GaussianSection.first_eq_of_line (g := field) (smooth.differentiableAt (by simp)) areaDeriv
  change gradient field jet.2.2 index = _
  rw [← rate]
  change gradient field jet.2.2 index = fderiv ℝ field jet.2.2 (Round.axis index)
  rw [← inner_gradient_left (f := field), Round.axis, EuclideanSpace.inner_single_right]
  simp

end Cartan.SphereBoxAreaJets
