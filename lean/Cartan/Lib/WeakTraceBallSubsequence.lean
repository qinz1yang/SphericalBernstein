import Cartan.Lib.PhysicalWeakTraceLimit

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Cartan.WeakTraceBallSubsequence

open PhysicalSchauderAtlas PhysicalWeakTraceLimit

theorem exists_value_subsequence {dim : ℕ} {radius : ℝ} {sequence : ℕ → Vec dim → ℝ}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (converges : ConvergesOnBall radius sequence value derivative)
    (indices : ℕ → ℕ) (cofinal : Tendsto indices atTop atTop) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ᵐ point ∂volume.restrict (ball dim radius),
      Tendsto (fun index => sequence (indices (sub index)) point) atTop (𝓝 (value point)) := by
  let measure := volume.restrict (ball dim radius)
  let err (index : ℕ) (point : Vec dim) := (sequence (indices index) point - value point) ^ 2 +
    ‖gradient (sequence (indices index)) point - derivative point‖ ^ 2
  have positive (index point) : 0 ≤ err index point := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have integrable (index) : Integrable (err index) measure := converges.1 (indices index)
  have small : Tendsto (fun index => ∫ point, err index point ∂measure) atTop (𝓝 0) :=
    converges.2.comp cofinal
  have norm_eq (index) : eLpNorm (err index - (0 : Vec dim → ℝ)) 1 measure =
      ENNReal.ofReal (∫ point, err index point ∂measure) := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (integrable index).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (integrable index) (ae_of_all _ (positive index))]
    exact lintegral_congr fun point => Real.enorm_eq_ofReal (positive index point)
  have inMeasure : TendstoInMeasure measure err atTop (0 : Vec dim → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) (by norm_num) (by norm_num)
    simp only [norm_eq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp small
  obtain ⟨sub, mono, pointwise⟩ := inMeasure.exists_seq_tendsto_ae
  refine ⟨sub, mono, ?_⟩
  filter_upwards [pointwise] with point limit
  apply Metric.tendsto_nhds.mpr
  intro tolerance ht
  filter_upwards [(tendsto_order.mp limit).2 (tolerance ^ 2) (sq_pos_of_pos ht)] with index hi
  rw [Real.dist_eq]
  apply (sq_lt_sq₀ (abs_nonneg _) ht.le).mp
  rw [sq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hi

end Cartan.WeakTraceBallSubsequence
