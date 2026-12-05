import Cartan.Lib.PhysicalBaseMeridianForms
import Cartan.Lib.CompactCarrierTravelTime

noncomputable section

open Real Set
open scoped InnerProductSpace

namespace Cartan.PhysicalMeridianCoordinatePaths

open PhysicalOrderedPairReduction PhysicalSectionDistanceSupport PhysicalBaseMeridianForms
open CompactCarrierTravelTime

private theorem angle_square {angle : ℝ} (limited : |angle| ≤ Real.pi / 2) :
    4 * angle ^ 2 ≤ Real.pi ^ 2 * (1 - Real.cos angle) := by
  let weight := 2 * |angle| / Real.pi
  have hweight : weight ∈ Icc 0 1 := ⟨by dsimp [weight]; positivity,
    (div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩
  have mix := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show Real.pi / 4 ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (sub_nonneg.mpr hweight.2) hweight.1 (sub_add_cancel 1 weight)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at mix
  have arg : weight * (Real.pi / 4) = |angle| / 2 := by dsimp [weight]; field_simp; ring
  rw [arg] at mix
  have low : √2 * |angle| ≤ Real.pi * Real.sin (|angle| / 2) := by
    have eq : weight * (√2 / 2) = √2 * |angle| / Real.pi := by dsimp [weight]; ring
    rw [eq] at mix
    linarith only [(div_le_iff₀ Real.pi_pos).mp mix]
  have hsq := (sq_le_sq₀ (by positivity) ((show 0 ≤ √2 * |angle| by positivity).trans low)).mpr low
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs, mul_pow, Real.sin_sq_eq_half_sub,
    show 2 * (|angle| / 2) = |angle| by ring, Real.cos_abs] at hsq
  nlinarith only [hsq]

def routeLength (left right : ℝ × ℝ) :=
  |left.1 - right.1| + min (Real.sin left.1) (Real.sin right.1) * |left.2 - right.2|

theorem chord_square (left right : ℝ × ℝ) :
    ‖source left - source right‖ ^ 2 = 2 * (1 - Real.cos (left.1 - right.1)) +
      2 * Real.sin left.1 * Real.sin right.1 * (1 - Real.cos (left.2 - right.2)) := by
  rw [norm_sub_sq_real, source_norm, source_norm]
  simp [source, sourceSection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, Real.cos_sub]
  ring

theorem route_le_chord {left right : ℝ × ℝ} (hl : left ∈ domain) (hr : right ∈ domain) :
    routeLength left right ≤ Real.pi / 2 * ‖source left - source right‖ := by
  have first := angle_square (angle := left.1 - right.1) (abs_le.mpr
    ⟨by linarith [hl.1.1, hr.1.2], by linarith [hl.1.2, hr.1.1]⟩)
  have second := angle_square (angle := left.2 - right.2) (abs_le.mpr
    ⟨by linarith [hl.2.1, hr.2.2, Real.pi_pos], by linarith [hl.2.2, hr.2.1, Real.pi_pos]⟩)
  let radius := min (Real.sin left.1) (Real.sin right.1)
  have radial (pair : ℝ × ℝ) (hp : pair ∈ domain) : 0 ≤ Real.sin pair.1 :=
    Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 (by linarith [hp.1.2, Real.pi_pos])
  have rpos : 0 ≤ radius := le_min (radial left hl) (radial right hr)
  have rsq : radius ^ 2 ≤ Real.sin left.1 * Real.sin right.1 := by
    rw [sq]
    exact mul_le_mul (min_le_left ..) (min_le_right ..) rpos (radial left hl)
  have upper := mul_le_mul_of_nonneg_right rsq
    (mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr (Real.cos_le_one (left.2 - right.2))))
  have routePos : 0 ≤ routeLength left right := add_nonneg (abs_nonneg _) (mul_nonneg rpos (abs_nonneg _))
  apply (sq_le_sq₀ routePos (by positivity)).mp
  rw [mul_pow, chord_square]
  change (|left.1 - right.1| + radius * |left.2 - right.2|) ^ 2 ≤ _
  have cauchy : (|left.1 - right.1| + radius * |left.2 - right.2|) ^ 2 ≤
      2 * ((left.1 - right.1) ^ 2 + radius ^ 2 * (left.2 - right.2) ^ 2) := by
    nlinarith only [sq_nonneg (|left.1 - right.1| - radius * |left.2 - right.2|),
      sq_abs (left.1 - right.1),
      congrArg (radius ^ 2 * ·) (sq_abs (left.2 - right.2))]
  nlinarith only [first, mul_le_mul_of_nonneg_left second (sq_nonneg radius), upper, cauchy]

private theorem coordinate_trip {center : PhysicalCenter} {dim : ℕ} (bounds : baseBounds dim center)
    {extension : (ℝ × ℝ) → Vec 4} (smooth : ContDiff ℝ 4 extension) (agrees : EqOn extension (points center).uncurry domain)
    {carrier : Set (Vec 4)} (includes : MapsTo extension domain carrier) {left right : ℝ × ℝ}
    (hl : left ∈ domain) (hr : right ∈ domain) {speed : ℝ} (pos : 0 ≤ speed)
    (square : ∀ time ∈ Icc (0 : ℝ) 1, sourceSquare (AffineMap.lineMap left right time).1 (right - left) ≤ speed ^ 2) :
    Trip carrier (extension left) (extension right) (7 * speed) := by
  let path := AffineMap.lineMap (k := ℝ) left right
  have inside {time : ℝ} (ht : time ∈ Icc 0 1) : path time ∈ domain :=
    ((convex_Icc ..).prod (convex_Icc ..)).lineMap_mem hl hr ht
  have derivative (time : ℝ) : HasDerivAt (extension ∘ path) (fderiv ℝ extension (path time) (right - left)) time :=
    (smooth.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt time (AffineMap.hasDerivAt_lineMap ..)
  have bound (time : ℝ) (ht : time ∈ Icc 0 1) : ‖fderiv ℝ extension (path time) (right - left)‖ ≤ 7 * speed := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have upper := stretch_signed bounds smooth agrees (inside ht) (right - left)
    nlinarith only [upper, square time ht]
  have trip := trip_of_unit_interval (curve := extension ∘ path) (by positivity : 0 ≤ 7 * speed)
    (fun time ht => includes (inside ht)) (fun first hf last hh => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun site _ => (derivative site).hasDerivWithinAt) bound hh hf)
  simpa [path] using trip

theorem route_trip {center : PhysicalCenter} {dim : ℕ} (bounds : baseBounds dim center)
    {extension : (ℝ × ℝ) → Vec 4} (smooth : ContDiff ℝ 4 extension) (agrees : EqOn extension (points center).uncurry domain)
    {carrier : Set (Vec 4)} (includes : MapsTo extension domain carrier) {left right : ℝ × ℝ} (hl : left ∈ domain)
    (hr : right ∈ domain) : Trip carrier (extension left) (extension right) (7 * routeLength left right) := by
  have radial {first last : ℝ × ℝ} (hf : first ∈ domain) (he : last ∈ domain) (vertical : first.2 = last.2) :
      Trip carrier (extension first) (extension last) (7 * |first.1 - last.1|) := by
    apply coordinate_trip bounds smooth agrees includes hf he (abs_nonneg _)
    intro time _
    simp [sourceSquare, vertical, sq_abs, sub_sq_comm]
  have angular {first last : ℝ × ℝ} (hf : first ∈ domain) (he : last ∈ domain) (horizontal : first.1 = last.1) :
      Trip carrier (extension first) (extension last) (7 * (Real.sin first.1 * |first.2 - last.2|)) := by
    have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi hf.1.1 (by linarith [hf.1.2, Real.pi_pos])
    apply coordinate_trip bounds smooth agrees includes hf he (mul_nonneg nonneg (abs_nonneg _))
    intro time _
    simp [sourceSquare, AffineMap.lineMap_apply_module', horizontal, mul_pow, sq_abs, sub_sq_comm]
  rcases le_total (Real.sin left.1) (Real.sin right.1) with le | ge
  · let corner := (left.1, right.2)
    have hc : corner ∈ domain := ⟨hl.1, hr.2⟩
    have both := (angular hl hc rfl).append (radial hc hr rfl)
    convert both using 1
    dsimp [corner, routeLength]
    rw [min_eq_left le]
    ring
  · let corner := (right.1, left.2)
    have hc : corner ∈ domain := ⟨hr.1, hl.2⟩
    have both := (radial hl hc rfl).append (angular hc hr rfl)
    convert both using 1
    dsimp [corner, routeLength]
    rw [min_eq_right ge]
    ring

end Cartan.PhysicalMeridianCoordinatePaths
