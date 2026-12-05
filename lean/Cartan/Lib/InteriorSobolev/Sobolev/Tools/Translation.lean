import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.TranslationEstimate

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise

namespace Cartan.TraceRegularity.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem eLpNorm_translate_sub_le_smul_eLpNorm_fderiv
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h : E) :
    eLpNorm (fun x => φ x - φ (x - h)) p volume ≤
      ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => ‖fderiv ℝ φ x‖) p volume := by
  exact Cartan.TraceRegularity.Analysis.Sobolev.eLpNorm_sub_translate_le_norm_mul_eLpNorm_fderiv
    (μ := volume) hp_one hp_top (hφ.of_le (by norm_cast)) h

end Cartan.TraceRegularity.Analysis.Sobolev
