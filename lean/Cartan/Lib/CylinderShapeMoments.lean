import Cartan.Lib.SmoothCylinderCellCalculus

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Cartan.CylinderShapeMoments

open SmoothCylinderCellCalculus CylinderGridFaceMeans

private theorem edge_moment {height slope : ℝ → ℝ} (derivative : ∀ point, HasDerivAt height (slope point) point)
    (regular : Continuous slope) (top : Bool) :
    (∫ point in (0 : ℝ)..1, (if top then point else point - 1) * slope point) =
      height (if top then 1 else 0) - ∫ point in (0 : ℝ)..1, height point := by
  have base (shift : ℝ) := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun point => point - shift) (u' := fun _ => 1) (v := height) (v' := slope)
    (fun point _ => (hasDerivAt_id point).sub_const shift) (fun point _ => derivative point)
    (continuous_const.intervalIntegrable _ _) (regular.intervalIntegrable _ _)
  cases top
  · simpa using base 1
  · simpa using base 0

private theorem focal_moment {height slope : ℝ → ℝ} (derivative : ∀ point, HasDerivAt height (slope point) point)
    (regular : Continuous slope) :
    (∫ point in (0 : ℝ)..1, 2 * (1 - point) * ((point - 1) / 2 * slope point)) =
      height 0 - ∫ point in (0 : ℝ)..1, 2 * (1 - point) * height point := by
  have base := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun point => -((1 - point) ^ 2)) (u' := fun point => 2 * (1 - point)) (v := height) (v' := slope)
    (fun point _ => by
      convert (((hasDerivAt_const point (1 : ℝ)).sub (hasDerivAt_id point)).pow 2).neg using 1
      · rfl
      · simp)
    (fun point _ => derivative point) (by apply Continuous.intervalIntegrable; fun_prop) (regular.intervalIntegrable _ _)
  convert base using 1
  · apply intervalIntegral.integral_congr
    intro _ _
    ring
  · ring_nf

private theorem radial_moment (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry)
    (top : Bool) :
    cell.average (fun time angle => (if top then time else time - 1) * derivAxis 0 height time angle) =
      (∫ angle in (0 : ℝ)..1, density cell.col.val angle * height (if top then 1 else 0) angle) - cell.average height := by
  have regular := partial_cont smooth 0
  have test_cont := smooth.continuous
  have continuous_shape : Continuous (fun point : ℝ × ℝ => if top then point.1 else point.1 - 1) := by
    cases top <;> simp <;> fun_prop
  rw [normalize_swap cell (field := fun time angle => (if top then time else time - 1) * derivAxis 0 height time angle)
    (continuous_shape.mul regular), normalize_swap cell test_cont]
  have per_angle (angle : ℝ) := edge_moment (height := fun time => height time angle)
    (slope := fun time => derivAxis 0 height time angle)
    (fun time => by simpa only [partial_eq smooth, ↓reduceIte] using radial_deriv smooth time angle)
    (regular.comp (continuous_id.prodMk continuous_const)) top
  simp_rw [per_angle, mul_sub]
  apply intervalIntegral.integral_sub <;> apply Continuous.intervalIntegrable
  · exact (density_cont cell).mul (test_cont.comp (continuous_const.prodMk continuous_id))
  · apply (density_cont cell).mul
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun angle time => height time angle)
      (test_cont.comp continuous_swap) 0 1

private theorem angular_bottom (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    cell.average (fun time angle => (angle - 1) / (if cell.col.val + 1 = 56 then 2 else 1) *
      derivAxis 1 height time angle) = (∫ time in (0 : ℝ)..1, height time 0) - cell.average height := by
  rw [normalize, normalize]
  have angle_w (time : ℝ) : (∫ angle in (0 : ℝ)..1, density cell.col.val angle *
      ((angle - 1) / (if cell.col.val + 1 = 56 then 2 else 1) * derivAxis 1 height time angle)) =
      height time 0 - ∫ angle in (0 : ℝ)..1, density cell.col.val angle * height time angle := by
    have der (angle : ℝ) : HasDerivAt (height time) (derivAxis 1 height time angle) angle := by
      simpa [partial_eq smooth] using angular_deriv smooth time angle
    have cont : Continuous (derivAxis 1 height time) := (partial_cont smooth 1).comp (continuous_const.prodMk continuous_id)
    by_cases focal : cell.col.val + 1 = 56
    · simpa [density, focal] using focal_moment der cont
    · simpa [density, focal] using edge_moment der cont false
  simp_rw [angle_w]
  apply intervalIntegral.integral_sub <;> apply Continuous.intervalIntegrable
  · exact smooth.continuous.comp (continuous_id.prodMk continuous_const)
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun time angle => density cell.col.val angle * height time angle)
      (((density_cont cell).comp continuous_snd).mul smooth.continuous) 0 1

private theorem angular_top (cell : Cell .cylinder) (ordinary : cell.col.val + 1 < 56)
    {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) :
    cell.average (fun time angle => angle * derivAxis 1 height time angle) =
      (∫ time in (0 : ℝ)..1, height time 1) - cell.average height := by
  simp only [normalize, density, if_neg ordinary.ne, one_mul]
  have angle_w (time : ℝ) : (∫ angle in (0 : ℝ)..1, angle * derivAxis 1 height time angle) =
      height time 1 - ∫ angle in (0 : ℝ)..1, height time angle := by
    apply edge_moment (top := true)
    · intro angle
      simpa [partial_eq smooth] using angular_deriv smooth time angle
    · exact (partial_cont smooth 1).comp (continuous_const.prodMk continuous_id)
  simp_rw [angle_w]
  apply intervalIntegral.integral_sub <;> apply Continuous.intervalIntegrable
  · exact smooth.continuous.comp (continuous_id.prodMk continuous_const)
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' smooth.continuous 0 1

theorem shape_moment (cell : Cell .cylinder) {height : Field ℝ} (smooth : ContDiff ℝ 1 height.uncurry) (face : Fin 4) :
    cell.average (fun time angle => cell.shape face time angle * derivAxis (faceAxis face) height time angle) =
      cellMeans cell height face - (if cell.present face then cell.average height else 0) := by
  fin_cases face
  · simpa [Cell.shape, Cell.present, faceAxis, cellMeans] using radial_moment cell smooth false
  · simpa [Cell.shape, Cell.present, faceAxis, cellMeans] using radial_moment cell smooth true
  · simpa [Cell.shape, Cell.present, faceAxis, cellMeans, Mesh.cols] using angular_bottom cell smooth
  · by_cases ordinary : cell.col.val + 1 < 56
    · simpa [Cell.shape, Cell.present, faceAxis, cellMeans, Mesh.cols, ordinary] using angular_top cell ordinary smooth
    · simp [Cell.shape, Cell.present, faceAxis, cellMeans, Mesh.cols, ordinary, Cell.average, squareIntegral]

end Cartan.CylinderShapeMoments
