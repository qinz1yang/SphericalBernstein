import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher

open MeasureTheory Filter Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal

namespace ContDiffBump

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem lipschitz_normed_convolution (φ : ContDiffBump (0 : E)) {f : E → F} {C : ℝ≥0}
    (hf : LipschitzWith C f) : LipschitzWith C (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hi (x : E) : Integrable (fun t => φ.normed μ t • f (x - t)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hf.continuous x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [convolution_def, lsmul_apply, dist_eq_norm]
  rw [← integral_sub (hi x) (hi y)]
  calc
    ‖∫ t, φ.normed μ t • f (x - t) - φ.normed μ t • f (y - t) ∂μ‖ ≤
        ∫ t, φ.normed μ t * ((C : ℝ) * ‖x - y‖) ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      filter_upwards [] with t
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hf.dist_le_mul (x - t) (y - t)
    _ = (C : ℝ) * ‖x - y‖ := by rw [integral_mul_const, φ.integral_normed, one_mul]

end ContDiffBump

namespace ContDiffBump

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem hasFDerivAt_normed_convolution_of_lipschitz
    (φ : ContDiffBump (0 : E)) {f : E → F} {C : ℝ≥0}
    (hf : LipschitzWith C f) (x : E) :
    HasFDerivAt (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f)
      ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x) x := by
  have hi (y : E) : Integrable (fun t => φ.normed μ t • f (y - t)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
      φ.integrable_normed.locallyIntegrable hf.continuous y
  have hm : AEStronglyMeasurable (fun t => φ.normed μ t • fderiv ℝ f (x - t)) μ := by
    exact φ.continuous_normed.aestronglyMeasurable.smul
      ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hd : ∀ᵐ t ∂μ, DifferentiableAt ℝ f (x - t) := by
    exact (μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hf.ae_differentiableAt (μ := μ))
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := fun y t => φ.normed μ t • f (y - t))
    (F' := fun t => φ.normed μ t • fderiv ℝ f (x - t))
    (bound := fun t => φ.normed μ t * (C : ℝ))
    (s := Set.univ) Filter.univ_mem (fun y _ => (hi y).aestronglyMeasurable) (hi x) hm
    (by
      filter_upwards [] with t y _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
      simpa only [sub_sub_sub_cancel_right] using hf.norm_sub_le (y - t) (x - t))
    (φ.integrable_normed.mul_const (C : ℝ))
    (by
      filter_upwards [hd] with t ht
      simpa [Function.comp_def, Pi.smul_def, Pi.sub_def] using (ht.hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub (hasFDerivAt_const t x))).const_smul (φ.normed μ t))
  exact h.2

end ContDiffBump

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {μ : Measure E}

omit [FiniteDimensional ℝ F] in
theorem LipschitzWith.locallyIntegrable_fderiv [CompleteSpace F] [SecondCountableTopology F]
    [IsLocallyFiniteMeasure μ]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) :
    LocallyIntegrable (fderiv ℝ f) μ := by
  apply locallyIntegrable_iff.mpr
  intro k hk
  exact (integrableOn_const (C := (C : ℝ)) hk.measure_ne_top).mono'
    (measurable_fderiv ℝ f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf)

namespace ContDiffBump

variable [μ.IsAddHaarMeasure]

theorem ae_fderiv_normed_convolution_tendsto_of_lipschitz
    {ι : Type*} {φ : ι → ContDiffBump (0 : E)} {l : Filter ι} {K : ℝ}
    {f : E → F} {C : ℝ≥0}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    (hφ_ratio : ∀ᶠ i in l, (φ i).rOut ≤ K * (φ i).rIn)
    (hf : LipschitzWith C f) :
    ∀ᵐ x ∂μ, Tendsto (fun i => fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) x)
      l (𝓝 (fderiv ℝ f x)) := by
  filter_upwards [ae_convolution_tendsto_right_of_locallyIntegrable hφ hφ_ratio
    (hf.locallyIntegrable_fderiv (μ := μ))] with x hx
  exact hx.congr (fun i => ((φ i).hasFDerivAt_normed_convolution_of_lipschitz hf x).fderiv.symm)

end ContDiffBump

end
