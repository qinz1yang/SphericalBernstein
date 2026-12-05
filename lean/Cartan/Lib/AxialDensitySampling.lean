import Cartan.Spec.hilbert_polynomial_cosine_sampling

noncomputable section

open MeasureTheory

namespace Cartan.AxialSampling

theorem density_sampling (sampling : Cartan.Spec.hilbert_polynomial_cosine_sampling)
    (site value : Type) [MeasurableSpace site] [NormedAddCommGroup value]
    [InnerProductSpace ℝ value] [CompleteSpace value] (measure : Measure site)
    (forcing : ℝ → site → value) (density : ℝ → site → ℝ) (envelope : site → ℝ)
    (weighted : ℝ → Lp value 2 measure) (angles : Finset ℝ) (degree : ℕ)
    (coeff : Fin (degree + 1) → Lp value 2 measure) (mesh factor error sampleBound : ℝ)
    (net : angleNet angles mesh) (mesh_lt : (degree : ℝ) * mesh < Real.pi / 2)
    (comparison : DensityComparison measure forcing density envelope weighted angles factor)
    (approx : approximates coeff weighted error)
    (samples : ∀ angle ∈ angles,
      integralNorm measure forcing density (Real.cos angle) ≤ sampleBound)
    (point : ℝ) (point_mem : point ∈ Set.Icc (-1 : ℝ) 1) :
    integralNorm measure forcing density point ≤
      factor * sampleBound / Real.cos ((degree : ℝ) * mesh) +
      (1 + 1 / Real.cos ((degree : ℝ) * mesh)) * error := by
  have weighted_int (x : ℝ) : Integrable (fun y => ‖weighted x y‖ ^ 2) measure := by
    simpa using (Lp.memLp (weighted x)).integrable_norm_rpow (by norm_num) (by norm_num)
  have weighted_norm (x : ℝ) :
      ‖weighted x‖ = Real.sqrt (∫ y, ‖weighted x y‖ ^ 2 ∂measure) := by
    rw [Lp.norm_def, (Lp.memLp (weighted x)).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have weighted_sq (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ∀ᵐ y ∂measure,
      ‖weighted x y‖ ^ 2 = ‖forcing x y‖ ^ 2 * envelope y ^ 2 := by
    filter_upwards [comparison.representative x hx] with y hy
    rw [hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  have density_le (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ∀ᵐ y ∂measure,
      0 ≤ ‖forcing x y‖ ^ 2 * density x y ∧
        ‖forcing x y‖ ^ 2 * density x y ≤ ‖weighted x y‖ ^ 2 := by
    filter_upwards [comparison.upper x hx, weighted_sq x hx] with y hy heq
    exact ⟨mul_nonneg (sq_nonneg _) hy.1,
      heq ▸ mul_le_mul_of_nonneg_left hy.2 (sq_nonneg _)⟩
  have density_int (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      Integrable (fun y => ‖forcing x y‖ ^ 2 * density x y) measure := by
    refine (weighted_int x).mono' (comparison.measurable x hx) ?_
    filter_upwards [density_le x hx] with y hy
    simpa [Real.norm_of_nonneg hy.1] using hy.2
  have cos_mem (angle : ℝ) : Real.cos angle ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have sample_norm (angle : ℝ) (ha : angle ∈ angles) :
      ‖weighted (Real.cos angle)‖ ≤ factor * sampleBound := by
    let x := Real.cos angle
    have ae_lower : ∀ᵐ y ∂measure,
        ‖weighted x y‖ ^ 2 ≤ factor ^ 2 * (‖forcing x y‖ ^ 2 * density x y) := by
      filter_upwards [weighted_sq x (cos_mem angle), comparison.lower angle ha] with y heq hy
      rw [heq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
    have hint := integral_mono_ae (weighted_int x)
      ((density_int x (cos_mem angle)).const_mul (factor ^ 2)) ae_lower
    rw [integral_const_mul] at hint
    have hsqrt := Real.sqrt_le_sqrt hint
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq comparison.factor_nonneg] at hsqrt
    rw [weighted_norm x]
    exact hsqrt.trans (mul_le_mul_of_nonneg_left (samples angle ha) comparison.factor_nonneg)
  have sample_poly (angle : ℝ) (ha : angle ∈ angles) :
      ‖polynomial coeff (Real.cos angle)‖ ≤ factor * sampleBound + error := by
    calc
      _ ≤ ‖weighted (Real.cos angle)‖ +
          ‖weighted (Real.cos angle) - polynomial coeff (Real.cos angle)‖ :=
        by
          simpa only [sub_sub_cancel] using norm_sub_le (weighted (Real.cos angle))
            (weighted (Real.cos angle) - polynomial coeff (Real.cos angle))
      _ ≤ _ := add_le_add (sample_norm angle ha) (approx _ (cos_mem angle))
  have poly := sampling (Lp value 2 measure) degree coeff angles mesh
    (factor * sampleBound + error) net mesh_lt sample_poly point point_mem
  have integral_le : integralNorm measure forcing density point ≤ ‖weighted point‖ := by
    rw [integralNorm, weighted_norm]
    exact Real.sqrt_le_sqrt (integral_mono_ae (density_int point point_mem)
      (weighted_int point) ((density_le point point_mem).mono fun _ hy => hy.2))
  calc
    _ ≤ ‖weighted point‖ := integral_le
    _ ≤ ‖polynomial coeff point‖ + ‖weighted point - polynomial coeff point‖ :=
      by
        have heq : weighted point = polynomial coeff point +
            (weighted point - polynomial coeff point) := by abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
    _ ≤ (factor * sampleBound + error) / Real.cos ((degree : ℝ) * mesh) + error :=
      add_le_add poly (approx point point_mem)
    _ = _ := by ring

end Cartan.AxialSampling
