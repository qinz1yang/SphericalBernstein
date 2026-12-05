import Cartan.Lib.CylinderOrthogonalTrace
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.SignedStripBarrierCalculus

noncomputable section

open Filter Real
open scoped Topology ContDiff

namespace Cartan.AngularCylinder

variable {size : ℕ} {point : Point size} {field : Point size → ℝ}

theorem grad_stripQuadratic (hf : DifferentiableAt ℝ field point) (center sign scale : ℝ) :
    grad (stripQuadraticTest field center sign scale) point = sign • grad field point +
      (2 * scale * (point.1 - center)) • timeAxis := by
  have time := ((hasFDerivAt_fst (𝕜 := ℝ) (p := point)).sub_const center).pow 2
  have full := (hf.hasFDerivAt.const_mul sign).add (time.const_mul scale)
  have ang := hf.hasFDerivAt.comp point.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 point.2)
  have angQuad := (ang.const_mul sign).add_const (scale * (point.1 - center) ^ 2)
  have angEq : gradient (fun pos => stripQuadraticTest field center sign scale (point.1,pos)) point.2 =
      sign • gradient (fun pos => field (point.1,pos)) point.2 := by
    apply (InnerProductSpace.toDual ℝ (Vector size)).injective
    rw [map_smul, toDual_gradient, toDual_gradient, show fderiv ℝ (fun pos => stripQuadraticTest field center sign scale (point.1,pos)) point.2 = _ from angQuad.fderiv,
      show fderiv ℝ (fun pos => field (point.1,pos)) point.2 = _ from ang.fderiv]
  unfold grad
  rw [angEq, show fderiv ℝ (stripQuadraticTest field center sign scale) point = _ from full.fderiv]
  apply Prod.ext
  · simp [tangent, timeAxis]; ring
  · simp [tangent, real_inner_smul_right, smul_sub, smul_smul, timeAxis]

theorem hessian_stripQuadratic (hf : ContDiffAt ℝ ∞ field point) (center sign scale : ℝ) (vec : Point size) :
    hessian (stripQuadraticTest field center sign scale) point vec vec = sign * hessian field point vec vec +
      2 * scale * vec.1 ^ 2 := by
  have reg := (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).eventually (by norm_num)
  have eqn : grad (stripQuadraticTest field center sign scale) =ᶠ[𝓝 point] fun pos =>
      sign • grad field pos + (2 * scale * (pos.1 - center)) • timeAxis :=
    reg.mono (fun _ hv => grad_stripQuadratic (hv.differentiableAt (by norm_num)) center sign scale)
  have hs := ((hasFDerivAt_fst (𝕜 := ℝ) (p := point)).sub_const center).const_mul (2 * scale)
  have full := (((gradSmoothAt hf).differentiableAt (by simp)).hasFDerivAt.const_smul sign).add (hs.smul_const (timeAxis (size := size)))
  unfold hessian
  rw [eqn.fderiv_eq, show fderiv ℝ (fun pos : Point size => sign • grad field pos + (2 * scale * (pos.1 - center)) • timeAxis) point = _ from full.fderiv]
  simp [tangent]; ring

private theorem length_smul (scalar : ℝ) (vec : Point size) : length (scalar • vec) = |scalar| * length vec := by
  apply (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (abs_nonneg _) (length_nonneg _))).mp
  simp [length_sq, mul_pow, sq_abs]; ring

private theorem cut_smul (normal vec : Point size) (scalar : ℝ) : cutNormal normal (scalar • vec) = scalar • cutNormal normal vec := by
  simp [cutNormal, smul_sub, smul_smul]

theorem quadratic_contact_bound {graph : LevelGraph size} {drift : ℝ → ℝ}
    {speed curvature force center width sign scale : ℝ} (hp : point ∈ graph.carrier) (hn : graph.positivePairing point)
    (hslope : graph.slope point ≤ 1 / 16) (hspeed : length (grad graph.distance point) ≤ speed)
    (hhess : hessianBound graph.distance point curvature) (hmean : |weightedMean drift graph.defining point| ≤ force)
    (hdrift : |drift point.1| ≤ 22) (slow : 1 ≤ speed) (curv : 0 ≤ curvature) (hforce : force ∈ Set.Icc 0 1)
    (window : |point.1 - center| ≤ width) (hsign : |sign| = 1) (hs : 0 < scale)
    (critical : levelProjection graph.defining point (grad (stripQuadraticTest graph.distance center sign scale) point) = 0)
    (nonpos : levelDriftOperator drift graph.defining (stripQuadraticTest graph.distance center sign scale) point ≤ 0) :
    stripResponse speed curvature width * scale ≤ |parallelTrace drift graph.distance point| + speed * force := by
  let distanceGrad := grad graph.distance point
  let normal := unitNormal graph.defining point
  let parallel := unitNormal graph.distance point
  let speedAt := length distanceGrad
  let slope := length (cutNormal normal distanceGrad)
  let test := stripQuadraticTest graph.distance center sign scale
  let beta := 2 * scale * (point.1 - center)
  let coeff := pairing distanceGrad normal
  let mean := weightedMean drift graph.defining point
  let trace := fun norm : Point size => tangentTrace point norm (hessianForm graph.distance point)
  have hunit : ‖point.2‖ = 1 := hp.2.1
  have hlen : 1 ≤ speedAt := angular_unit_length hp
  have hnunit : pairing normal normal = 1 := normal_length_one (pairing_pos_regular hn)
  have hpunit : pairing parallel parallel = 1 := normal_length_one (by linarith : 0 < speedAt)
  have nt : IsCylTangent point normal := normal_mem hunit _
  have pt : IsCylTangent point parallel := normal_mem hunit _
  have ntime : |normal.1| ≤ 1 := by
    rw [dot_self] at hnunit
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg ‖normal.2‖])
  have time_len : length (timeAxis (size := size)) = 1 := by norm_num [timeAxis, length, pairing]
  have slope_le : slope ≤ 1 / 16 := by
    simpa only [slope, cutNormal, distanceGrad, normal, LevelGraph.slope, levelProjection, tangent_fixed (grad_mem hunit _)] using hslope
  have coeff_le : |coeff| ≤ speed := (abs_dot_unit hnunit).trans hspeed
  have center_small : |beta| ≤ 2 * scale * width := by
    simpa [beta, abs_mul, abs_of_pos hs] using mul_le_mul_of_nonneg_left window (by positivity : 0 ≤ 2 * scale)
  have gd := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds hp.1)
  have gtest : grad test point = sign • distanceGrad + beta • timeAxis := grad_stripQuadratic (gd.differentiableAt (by simp)) ..
  have eqcut : cutNormal normal (sign • distanceGrad + beta • timeAxis) = 0 := by
    change levelProjection graph.defining point (grad test point) = 0 at critical
    unfold levelProjection at critical
    rwa [tangent_fixed (grad_mem hunit _), gtest] at critical
  have proj_eq : sign • cutNormal normal distanceGrad = (-beta) • cutNormal normal timeAxis := by
    have split (first second : Point size) : cutNormal normal (first + second) = cutNormal normal first + cutNormal normal second := by
      simp [cutNormal, add_smul]; abel
    rw [split, cut_smul, cut_smul] at eqcut
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left eqcut
  have slope_beta : slope ≤ |beta| := by
    have proj := congrArg length proj_eq
    rw [length_smul, hsign, one_mul, length_smul, abs_neg] at proj
    exact proj.le.trans (by simpa [time_len] using mul_le_mul_of_nonneg_left (cut_le (vec := timeAxis) hnunit) (abs_nonneg beta))
  have tbound : (15 / 16 : ℝ) ^ 2 / speed ^ 2 ≤ 1 - normal.1 ^ 2 := by
    have dec : distanceGrad = cutNormal normal distanceGrad + coeff • normal := by simp [cutNormal, coeff]
    have angular : ‖distanceGrad.2‖ = 1 := graph.angular_unit _ hp.1 hunit
    have triangle := norm_add_le (cutNormal normal distanceGrad).2 (coeff • normal.2)
    have dec2 : distanceGrad.2 = (cutNormal normal distanceGrad).2 + coeff • normal.2 := congrArg Prod.snd dec
    rw [← dec2, angular, norm_smul, Real.norm_eq_abs] at triangle
    have angularBound := mul_le_mul_of_nonneg_right coeff_le (norm_nonneg normal.2)
    have projBound : length (cutNormal normal distanceGrad) ≤ 1 / 16 := slope_le
    have lower : 15 / 16 ≤ speed * ‖normal.2‖ := by
      linarith [angular_le_length (cutNormal normal distanceGrad)]
    have rhs := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 15/16) (mul_nonneg (by linarith : 0 ≤ speed) (norm_nonneg normal.2))).mpr lower
    rw [dot_self] at hnunit
    apply (div_le_iff₀ (by positivity)).2
    rw [show 1 - normal.1 ^ 2 = ‖normal.2‖ ^ 2 by linarith]
    simpa [mul_pow, mul_comm] using rhs
  have trace_diff : |trace normal - trace parallel| ≤ 2 * curvature * |beta| := by
    have dist : distanceGrad = speedAt • parallel := grad_eq_length_normal (by linarith : 0 < speedAt)
    have fact : slope = speedAt * length (cutNormal normal parallel) := by
      change length (cutNormal normal distanceGrad) = _
      conv_lhs => rw [dist, cut_smul, length_smul, abs_of_pos (by linarith : 0 < speedAt)]
    have small : length (cutNormal normal parallel) ≤ |beta| := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlen) (length_nonneg (cutNormal normal parallel))]
    have diff := hessian_normal_difference (size := size) (point := point) (form := hessianForm graph.distance point) hnunit hpunit hhess
    have eq : trace normal - trace parallel = hessian graph.distance point parallel parallel - hessian graph.distance point normal normal := by
      unfold trace
      rw [tangentTrace_eq nt hnunit, tangentTrace_eq pt hpunit]
      simp only [hessianForm, LinearMap.mk₂_apply]; ring
    rw [eq]
    exact diff.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have pTrace : parallelTrace drift graph.distance point = -trace parallel - drift point.1 * distanceGrad.1 := by
    unfold parallelTrace
    rw [weightedMean_trace]
    change speedAt * (-trace parallel / speedAt - drift point.1 * parallel.1) = _
    have fstEq : distanceGrad.1 = speedAt * parallel.1 := congrArg Prod.fst (grad_eq_length_normal (by linarith : 0 < speedAt))
    rw [fstEq]; field_simp [show speedAt ≠ 0 by linarith] <;> ring
  have critFull : sign • distanceGrad + beta • timeAxis = pairing (sign • distanceGrad + beta • timeAxis) normal • normal := sub_eq_zero.mp eqcut
  have axial := congrArg Prod.fst critFull
  change sign * distanceGrad.1 + beta * 1 = (pairing (sign • distanceGrad + beta • timeAxis) normal) * normal.1 at axial
  let coeffTest := sign * coeff + beta * normal.1
  have hct : pairing (grad test point) normal = coeffTest := by rw [gtest]; simp [coeffTest, coeff]
  have hctbound : |coeffTest| ≤ speed + |beta| := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul, hsign, one_mul]
    exact add_le_add coeff_le (by simpa using mul_le_mul_of_nonneg_left ntime (abs_nonneg beta))
  have testTrace : tangentTrace point normal (hessianForm test point) = sign * trace normal + 2 * scale * (1 - normal.1 ^ 2) := by
    rw [← time_tangentTrace nt hnunit]
    unfold trace tangentTrace
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    exact (hessian_stripQuadratic gd center sign scale _).trans (by simp [timeForm, hessianForm, pow_two])
  have op : levelDriftOperator drift graph.defining test point = tangentTrace point normal (hessianForm test point) +
      mean * pairing (grad test point) normal + drift point.1 * (grad test point).1 := by
    simp only [levelDriftOperator, tangentTrace, Fintype.sum_option]; rfl
  change levelDriftOperator drift graph.defining test point ≤ 0 at nonpos
  rw [op, testTrace, hct, gtest] at nonpos
  change sign * trace normal + 2 * scale * (1 - normal.1 ^ 2) + mean * coeffTest +
    drift point.1 * (sign * distanceGrad.1 + beta * 1) ≤ 0 at nonpos
  have msmall : -(speed * force + |beta|) ≤ mean * coeffTest := by
    have ab : |mean * coeffTest| ≤ force * (speed + |beta|) := by rw [abs_mul]; exact mul_le_mul hmean hctbound (abs_nonneg _) hforce.1
    nlinarith [(abs_le.1 ab).1, mul_le_mul_of_nonneg_right hforce.2 (abs_nonneg beta)]
  have bsmall : -(22 * |beta|) ≤ drift point.1 * beta := by
    have ab := mul_le_mul_of_nonneg_right hdrift (abs_nonneg beta)
    rw [← abs_mul] at ab; exact (abs_le.1 ab).1
  have diffsmall : -(2 * curvature * |beta|) ≤ sign * (trace normal - trace parallel) := by
    exact (abs_le.mp (show |sign * (trace normal - trace parallel)| ≤ _ by simpa [abs_mul, hsign] using trace_diff)).1
  have parallel_small : sign * parallelTrace drift graph.distance point ≤ |parallelTrace drift graph.distance point| :=
    (le_abs_self _).trans (by rw [abs_mul, hsign, one_mul])
  rw [pTrace] at parallel_small ⊢
  unfold stripResponse
  nlinarith only [diffsmall, parallel_small, msmall, bsmall, nonpos, mul_le_mul_of_nonneg_left tbound hs.le,
    mul_le_mul_of_nonneg_left center_small (show 0 ≤ 23 + 2 * curvature by linarith)]

end Cartan.AngularCylinder
