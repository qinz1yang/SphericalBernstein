import Mathlib
import Cartan.Lib.InteriorSobolev.Sobolev.Tools.DifferenceQuotient

noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace Cartan.TraceRegularity.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem contDiff_diffQuot_of_contDiff
    {v : E → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞)
      (Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h v) := by
  have h_translate :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : E => y + h • EuclideanSpace.single k 1) :=
    contDiff_id.add contDiff_const
  have h_comp :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : E => v (y + h • EuclideanSpace.single k 1)) :=
    hv.comp h_translate
  have h_sub :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun y : E => v (y + h • EuclideanSpace.single k 1) - v y) :=
    h_comp.sub hv
  have h_div :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h) := by
    have heq :
        (fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h) =
          fun y : E =>
            h⁻¹ • (v (y + h • EuclideanSpace.single k 1) - v y) := by
      funext y
      rw [div_eq_inv_mul, smul_eq_mul]
    rw [heq]
    exact h_sub.const_smul h⁻¹
  have heq_fun :
      (Cartan.TraceRegularity.Analysis.Sobolev.diffQuot k h v) =
        fun y : E => (v (y + h • EuclideanSpace.single k 1) - v y) / h := by
    funext y
    exact Cartan.TraceRegularity.Analysis.Sobolev.diffQuot_apply_of_ne
      (d := d) k hh v y
  rw [heq_fun]
  exact h_div

omit [NeZero d] in
theorem contDiff_translate (k : Fin d) (h : ℝ) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ (⊤ : ℕ∞) (Sobolev.translate k h φ) := by
  unfold Sobolev.translate
  have htrans_smooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : E => y + h • EuclideanSpace.single k 1) :=
    contDiff_id.add contDiff_const
  exact hφ.comp htrans_smooth

omit [NeZero d] in
theorem fderiv_translate_apply (k j : Fin d) (h : ℝ) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : E) :
    (fderiv ℝ (Sobolev.translate k h φ) x) (EuclideanSpace.single j 1) =
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1))
        (EuclideanSpace.single j 1) := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ_at : HasFDerivAt φ
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1))
      (x + h • EuclideanSpace.single k 1) :=
    (hφ_diff (x + h • EuclideanSpace.single k 1)).hasFDerivAt
  have h_translate_at : HasFDerivAt
      (fun z : E => z + h • EuclideanSpace.single k 1)
      (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const _
  have h_comp_at : HasFDerivAt
      (fun z : E => φ (z + h • EuclideanSpace.single k 1))
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1)) x := by
    have hcomp := hφ_at.comp x h_translate_at
    have heq :
        ((fderiv ℝ φ (x + h • EuclideanSpace.single k 1)).comp
            (ContinuousLinearMap.id ℝ E)) =
          fderiv ℝ φ (x + h • EuclideanSpace.single k 1) := by
      ext z
      rfl
    rw [heq] at hcomp
    exact hcomp
  have h_at : HasFDerivAt (Sobolev.translate k h φ)
      (fderiv ℝ φ (x + h • EuclideanSpace.single k 1)) x := h_comp_at
  rw [h_at.fderiv]

end Cartan.TraceRegularity.Analysis.Sobolev
