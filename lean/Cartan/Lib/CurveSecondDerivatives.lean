import Mathlib

/-!
Second derivatives along curves and lines, in one real variable.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Calculus

lemma second_deriv_unique' {φ φ1 φ2 : ℝ → ℝ} {a b : ℝ}
    (h1 : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt φ (φ1 s) s) (h2 : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt φ (φ2 s) s)
    (ha : HasDerivAt φ1 a 0) (hb : HasDerivAt φ2 b 0) : a = b := by
  have heq : φ1 =ᶠ[𝓝 0] φ2 := by
    filter_upwards [h1, h2] with s hs1 hs2
    exact hs1.unique hs2
  exact ha.unique (hb.congr_of_eventuallyEq heq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order chain rule along a curve. -/
lemma curve_second' (f : E → ℝ) (c c1 : ℝ → E) (c2 : E)
    (hf : ContDiffAt ℝ 2 f (c 0)) (hc : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt c (c1 s) s)
    (hc1 : HasDerivAt c1 c2 0) :
    (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s => f (c s)) (fderiv ℝ f (c s) (c1 s)) s) ∧
    HasDerivAt (fun s => fderiv ℝ f (c s) (c1 s))
      (fderiv ℝ (fderiv ℝ f) (c 0) (c1 0) (c1 0) + fderiv ℝ f (c 0) c2) 0 := by
  have hc0 : HasDerivAt c (c1 0) 0 := hc.self_of_nhds
  have hfe : ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ 2 f (c s) :=
    hc0.continuousAt.tendsto.eventually (hf.eventually (by simp))
  refine ⟨?_, ?_⟩
  · filter_upwards [hc, hfe] with s hs hfs
    exact (hfs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hs
  · have h1 : DifferentiableAt ℝ (fderiv ℝ f) (c 0) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc0
    exact h2.clm_apply hc1

/-- Second derivative along a line. -/
lemma line_second' (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) :
    (∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s => f (y + s • v)) (fderiv ℝ f (y + s • v) v) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (y + s • v) v) (fderiv ℝ (fderiv ℝ f) y v v) (0:ℝ) := by
  have hc : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => y + s • v) v s :=
    Eventually.of_forall fun s => by
      simpa using ((hasDerivAt_id s).smul_const v).const_add y
  have h := curve_second' f (fun s => y + s • v) (fun _ => v) 0 (by simpa using hf) hc
    (hasDerivAt_const _ _)
  simpa using h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma hasDerivAt_norm_line' (x u : F) (s : ℝ) (h : x + s • u ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖x + s • u‖) (⟪x + s • u, u⟫_ℝ / ‖x + s • u‖) s := by
  have h1 : HasDerivAt (fun s : ℝ => ‖x + s • u‖ ^ 2) (2 * ⟪x + s • u, u⟫_ℝ) s := by
    have := ((hasDerivAt_id s).smul_const u).const_add x
    simpa using this.norm_sq
  have hpos : 0 < ‖x + s • u‖ := norm_pos_iff.2 h
  have h2 := h1.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  convert h2 using 1
  field_simp

lemma hasDerivAt_norm_line_deriv' (x u : F) (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ => ⟪x + s • u, u⟫_ℝ / ‖x + s • u‖)
      ((‖u‖ ^ 2 - (⟪x, u⟫_ℝ / ‖x‖) ^ 2) / ‖x‖) 0 := by
  have hin : HasDerivAt (fun s : ℝ => ⟪x + s • u, u⟫_ℝ) (‖u‖ ^ 2) 0 := by
    have h := (((hasDerivAt_id (0:ℝ)).smul_const u).const_add x).inner ℝ (hasDerivAt_const (0:ℝ) u)
    simp only [inner_zero_right, zero_add, one_smul, id] at h
    rw [real_inner_self_eq_norm_sq] at h
    exact h
  have hn := hasDerivAt_norm_line' x u 0 (by simpa using hx)
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := hin.div hn (by simpa using hpos.ne')
  simp only [zero_smul, add_zero] at h
  convert h using 1
  field_simp

end Cartan.Calculus
