import Mathlib
import Cartan.Proof.spectral_dense_face_and_trial_comparisons

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Cartan.NegativePlaneSequentialTransfer

variable {Target : Type*} [AddCommGroup Target] [Module ℝ Target] {dim : ℕ}

def synthesis (family : Fin dim → Target) : (Fin dim → ℝ) →ₗ[ℝ] Target :=
  ∑ i, (LinearMap.proj i).smulRight (family i)

theorem synthesis_apply (family : Fin dim → Target) (coeff : Fin dim → ℝ) :
    synthesis family coeff = ∑ i, coeff i • family i := by simp [synthesis]

theorem of_sphere {value : Target → ℝ} (homogeneous : ∀ (scalar : ℝ) v,
    value (scalar • v) = scalar ^ 2 * value v) (map : (Fin dim → ℝ) →ₗ[ℝ] Target)
    (negative : ∀ coeff, ‖coeff‖ = 1 → value (map coeff) < 0) :
    Spectral.HasNegativePlane value dim := by
  have strict (coeff : Fin dim → ℝ) (hn : coeff ≠ 0) : value (map coeff) < 0 := by
    have hp := norm_pos_iff.mpr hn
    have hunit : ‖‖coeff‖⁻¹ • coeff‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hh := negative _ hunit
    rw [map_smul, homogeneous] at hh
    exact neg_of_mul_neg_right hh (sq_nonneg _)
  have hz : value 0 = 0 := by simpa using homogeneous 0 (0 : Target)
  exact Proof.DenseFaceTrial.plane_of_map value hz map strict

theorem of_sequence {value : Target → ℝ} (homogeneous : ∀ (scalar : ℝ) v,
    value (scalar • v) = scalar ^ 2 * value v) (maps : ℕ → (Fin dim → ℝ) →ₗ[ℝ] Target)
    (original : (Fin dim → ℝ) → ℝ) (negative : ∀ c, ‖c‖ = 1 → original c < 0)
    (converges : ∀ (idx : ℕ → ℕ), StrictMono idx → ∀ (coeff : ℕ → Fin dim → ℝ) (c : Fin dim → ℝ),
      (∀ n, ‖coeff n‖ = 1) → Tendsto coeff atTop (𝓝 c) →
      Tendsto (fun n => value (maps (idx n) (coeff n))) atTop (𝓝 (original c))) :
    Spectral.HasNegativePlane value dim := by
  classical
  suffices ∃ n, ∀ coeff, ‖coeff‖ = 1 → value (maps n coeff) < 0 by
    obtain ⟨n, hn⟩ := this
    exact of_sphere homogeneous _ hn
  by_contra! bad
  choose coeff unit nonneg using bad
  obtain ⟨c, hc, idx, hidx, hconv⟩ := (isCompact_sphere (0 : Fin dim → ℝ) 1).tendsto_subseq
    (fun n => (mem_sphere_zero_iff_norm.mpr (unit n)))
  exact (negative _ (mem_sphere_zero_iff_norm.mp hc)).not_ge (ge_of_tendsto
    (converges idx hidx (coeff ∘ idx) c (fun n => unit (idx n)) hconv)
    (Eventually.of_forall fun n => nonneg (idx n)))

end Cartan.NegativePlaneSequentialTransfer
