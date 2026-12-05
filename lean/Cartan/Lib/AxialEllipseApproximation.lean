import Cartan.Lib.AxialEllipseContour

noncomputable section

open Complex Metric Set
open scoped Real BigOperators

namespace Cartan.AxialSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def cauchyCoeff (f : ℂ → E) (radius : ℝ) (order : ℕ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, radius), z⁻¹ ^ order • z⁻¹ • f z

private def cauchyValue (f : ℂ → E) (radius : ℝ) (w : ℂ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, radius), (z - w)⁻¹ • f z

omit [CompleteSpace E] in
private theorem cauchyCoeff_bound (f : ℂ → E) {radius bound : ℝ} (hr : 0 < radius)
    (hbound : ∀ z : ℂ, ‖z‖ = radius → ‖f z‖ ≤ bound) (order : ℕ) :
    ‖cauchyCoeff f radius order‖ ≤ bound * radius⁻¹ ^ order := by
  unfold cauchyCoeff
  calc
    _ ≤ radius * (radius⁻¹ ^ order * (radius⁻¹ * bound)) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
      intro z hz
      simp only [mem_sphere_iff_norm, sub_zero] at hz
      simp only [norm_smul, norm_pow, norm_inv, hz]
      gcongr
      exact hbound z hz
    _ = _ := by field_simp

omit [CompleteSpace E] in
private theorem cauchyCoeff_hasSum (f : ℂ → E) {radius : ℝ}
    (hf : CircleIntegrable f 0 radius) {w : ℂ} (hw : ‖w‖ < radius) :
    HasSum (fun order : ℕ => w ^ order • cauchyCoeff f radius order)
      (cauchyValue f radius w) := by
  simpa only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
    sub_zero, zero_add, cauchyCoeff, cauchyValue] using hasSum_cauchyPowerSeries_integral hf hw

private theorem chebyshev_pair (angle : ℝ) (order : ℕ) :
    let w := exp ((angle : ℂ) * I)
    w ^ order + w⁻¹ ^ order =
      ((2 * (Polynomial.Chebyshev.T ℝ (order : ℤ)).eval (Real.cos angle) : ℝ) : ℂ) := by
  dsimp only
  rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, ofReal_mul, ofReal_ofNat, ofReal_cos]
  rw [inv_pow, ← exp_nat_mul, ← exp_neg]
  simp only [ofReal_mul, ofReal_natCast]
  rw [show (order : ℂ) * ((angle : ℂ) * I) = ((order : ℂ) * angle) * I by ring]
  unfold Complex.cos
  rw [show -((order : ℂ) * angle * I) = -((order : ℂ) * angle) * I by ring]
  ring

theorem ellipse_approximation (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] (projection : E →L[ℝ] R) (extension : ℂ → E)
    (degree : ℕ) (radius bound : ℝ) (hproj : ‖projection‖ ≤ 1)
    (ellipse : ellipseBound extension radius bound) :
    ∃ coeff : Fin (degree + 1) → R,
      approximates coeff (fun point : ℝ => projection (extension (point : ℂ)))
        (2 * bound / (radius ^ degree * (radius - 1))) := by
  obtain ⟨hr, _, domain, hopen, hmaps, hdiff, hbound⟩ := ellipse
  have hpos : 0 < radius := zero_lt_one.trans hr
  have hinv : radius⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let f (z : ℂ) := extension (joukowski z)
  have hd (z : ℂ) (hl : radius⁻¹ ≤ ‖z‖) (hu : ‖z‖ ≤ radius) :
      DifferentiableAt ℂ f z := by
    have hz : z ≠ 0 := by
      intro h
      simp only [h, norm_zero] at hl
      exact (inv_pos.mpr hpos).not_ge hl
    exact (hdiff.differentiableAt (hopen.mem_nhds (hmaps z hl hu))).comp z
      (((differentiableAt_id.add (differentiableAt_inv hz)).div_const 2))
  have hsym (z : ℂ) : f z⁻¹ = f z := by simp [f, joukowski, add_comm]
  have hint : CircleIntegrable f 0 radius := by
    apply ContinuousOn.circleIntegrable hpos.le
    intro z hz
    simp only [mem_sphere_iff_norm, sub_zero] at hz
    exact (hd z (hz ▸ hinv.le.trans hr.le) hz.le).continuousAt.continuousWithinAt
  let a := cauchyCoeff f radius
  let T (order : ℕ) := Polynomial.Chebyshev.T ℝ (order : ℤ)
  let coeff (index : Fin (degree + 1)) : R :=
    (∑ order : Fin (degree + 1), (2 * (T order).coeff index) • projection (a order)) -
      (if index.val = 0 then projection (a 0) else 0)
  refine ⟨coeff, fun point hp => ?_⟩
  have hpoly : polynomial coeff point =
      (∑ order : Fin (degree + 1), (2 * (T order).eval point) • projection (a order)) -
        projection (a 0) := by
    have heval (order : Fin (degree + 1)) :
        (T order).eval point = ∑ index : Fin (degree + 1), (T order).coeff index * point ^ index.val := by
      have hdeg : (T order).natDegree < degree + 1 := by
        simpa [T, Polynomial.Chebyshev.natDegree_T] using order.isLt
      rw [Polynomial.eval_eq_sum_range' hdeg]
      exact (Fin.sum_univ_eq_sum_range (fun index => (T order).coeff index * point ^ index)
        (degree + 1)).symm
    simp only [polynomial, coeff, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro order _
      rw [heval, Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro index _
      rw [smul_smul]
      congr 1
      ring
    · rw [Finset.sum_eq_single (0 : Fin (degree + 1))]
      · simp
      · intro index _ hne
        have hv : index.val ≠ 0 := fun heq => hne (Fin.ext heq)
        simp [hv]
      · simp
  let angle := Real.arccos point
  let w := exp ((angle : ℂ) * I)
  have hcos : Real.cos angle = point := Real.cos_arccos hp.1 hp.2
  have hw : ‖w‖ = 1 := norm_exp_ofReal_mul_I angle
  have hwi : ‖w⁻¹‖ = 1 := by simp [norm_inv, hw]
  have hj : joukowski w = (point : ℂ) := by
    have hh := chebyshev_pair angle 1
    simp only [pow_one, Int.natCast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, hcos] at hh
    unfold joukowski
    change (w + w⁻¹) / 2 = _
    rw [show w + w⁻¹ = ((2 * point : ℝ) : ℂ) from hh]
    push_cast
    ring
  let truncated (z : ℂ) : E := ∑ order : Fin (degree + 1), z ^ order.val • a order
  have hp_poly : projection (truncated w + truncated w⁻¹ - a 0) = polynomial coeff point := by
    rw [hpoly]
    simp only [truncated, map_sub, map_add, map_sum]
    congr 1
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro order _
      rw [← map_add, ← add_smul, show w ^ order.val + w⁻¹ ^ order.val =
        ((2 * (T order).eval point : ℝ) : ℂ) by simpa only [hcos, T] using chebyshev_pair angle order]
      have hscalar (scalar : ℝ) : (scalar : ℂ) = scalar • (1 : ℂ) := by
        simp [Complex.real_smul]
      rw [hscalar, smul_one_smul, map_smul]
  have hval : f w = cauchyValue f radius w + cauchyValue f radius w⁻¹ - a 0 := by
    simpa only [cauchyValue, a, cauchyCoeff, pow_zero, one_smul, smul_sub, smul_add] using
      symmetric_annulus_cauchy f hr hd hsym hw
  have htail (z : ℂ) (hz : ‖z‖ = 1) :
      ‖cauchyValue f radius z - truncated z‖ ≤ bound * radius⁻¹ ^ (degree + 1) / (1 - radius⁻¹) := by
    rw [norm_sub_rev]
    have hseries := cauchyCoeff_hasSum f hint (show ‖z‖ < radius by rwa [hz])
    rw [show truncated z = ∑ order ∈ Finset.range (degree + 1), z ^ order • a order by
      exact Fin.sum_univ_eq_sum_range (fun order => z ^ order • a order) (degree + 1)]
    apply norm_sub_le_of_geometric_bound_of_hasSum hinv _ hseries
    intro order
    simpa only [norm_smul, norm_pow, hz, one_pow, one_mul] using
      cauchyCoeff_bound f hpos hbound order
  have herr : ‖f w - (truncated w + truncated w⁻¹ - a 0)‖ ≤
      2 * bound / (radius ^ degree * (radius - 1)) := by
    rw [hval]
    have heq : cauchyValue f radius w + cauchyValue f radius w⁻¹ - a 0 -
        (truncated w + truncated w⁻¹ - a 0) =
        (cauchyValue f radius w - truncated w) + (cauchyValue f radius w⁻¹ - truncated w⁻¹) := by abel
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (htail w hw) (htail w⁻¹ hwi)).trans_eq ?_)
    simp only [pow_succ radius⁻¹ degree, inv_pow]
    have hsub : 1 - radius⁻¹ ≠ 0 := sub_ne_zero.mpr hinv.ne'
    have hrad : radius - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
    have hpow : radius ^ degree ≠ 0 := pow_ne_zero _ hpos.ne'
    field_simp
    ring
  change ‖projection (extension (point : ℂ)) - polynomial coeff point‖ ≤ _
  rw [← hj, ← hp_poly, ← map_sub]
  exact ((projection.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hproj)).trans herr

end Cartan.AxialSampling
