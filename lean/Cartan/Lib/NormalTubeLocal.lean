import Cartan.Lib.NormalTubePatch
import Cartan.Lib.NormalTubeInverse

/-!
The local tube map `(x, a, ρ) ↦ ρ (cos a X(x) + sin a N(X x))` of a chart is a local diffeomorphism
near `(y, 0, 1)`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

/-- The ambient tube map of a chart. -/
def tubeMap (N : Space (n + 2) → Space (n + 2)) (X : Space n → Space (n + 2))
    (z : Space n × ℝ × ℝ) : Space (n + 2) :=
  z.2.2 • normalPoint (X z.1) (N (X z.1)) z.2.1

theorem tubeMap_apply (N : Space (n + 2) → Space (n + 2)) (X : Space n → Space (n + 2))
    (z : Space n × ℝ × ℝ) :
    tubeMap N X z = z.2.2 • (Real.cos z.2.1 • X z.1 + Real.sin z.2.1 • N (X z.1)) := rfl

theorem tubeMap_one (N : Space (n + 2) → Space (n + 2)) (X : Space n → Space (n + 2))
    (x : Space n) (a : ℝ) : tubeMap N X (x, a, 1) = normalPoint (X x) (N (X x)) a := by
  simp [tubeMap]

/-- Norm of a normal point. -/
theorem norm_normalPoint {m : ℕ} {p v : Space m} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : ⟪p, v⟫_ℝ = 0) (a : ℝ) : ‖normalPoint p v a‖ = 1 := by
  have h2 : ‖normalPoint p v a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [normalPoint, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp, hv, hpv, real_inner_comm p v]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have h0 : 0 ≤ ‖normalPoint p v a‖ := norm_nonneg _
  nlinarith

theorem dist_normalPoint_le {m : ℕ} {p v : Space m} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : ⟪p, v⟫_ℝ = 0) (a : ℝ) : ‖normalPoint p v a - p‖ ≤ |a| := by
  have h2 : ‖normalPoint p v a - p‖ ^ 2 = 2 - 2 * Real.cos a := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [normalPoint, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp, hv,
      hpv, real_inner_comm p v]
    nlinarith [Real.sin_sq_add_cos_sq a]
  have hc : 1 - a ^ 2 / 2 ≤ Real.cos a := Real.one_sub_sq_div_two_le_cos
  have h0 : 0 ≤ ‖normalPoint p v a - p‖ := norm_nonneg _
  have : ‖normalPoint p v a - p‖ ^ 2 ≤ |a| ^ 2 := by rw [h2, sq_abs]; linarith
  nlinarith [abs_nonneg a]

namespace IsNormalChart

variable {P : Set (Space (n + 2))} {N : Space (n + 2) → Space (n + 2)} {X : Space n → Space (n + 2)}
  {U : Set (Space n)} (h : IsNormalChart P N X U)
include h

theorem norm_normalPoint_chart {y : Space n} (hy : y ∈ U) (a : ℝ) :
    ‖normalPoint (X y) (N (X y)) a‖ = 1 :=
  norm_normalPoint (h.norm_X hy) (h.norm_N hy) (h.inner_X_N hy) a

theorem contDiffOn_tubeMap : ContDiffOn ℝ ∞ (tubeMap N X) (U ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hX : ContDiffOn ℝ ∞ (fun z : Space n × ℝ × ℝ => X z.1) (U ×ˢ (univ : Set (ℝ × ℝ))) :=
    h.contDiffOn_X.comp contDiffOn_fst (fun z hz => hz.1)
  have hN : ContDiffOn ℝ ∞ (fun z : Space n × ℝ × ℝ => (N ∘ X) z.1) (U ×ˢ (univ : Set (ℝ × ℝ))) :=
    h.contDiffOn_N.comp contDiffOn_fst (fun z hz => hz.1)
  have ha : ContDiff ℝ ∞ (fun z : Space n × ℝ × ℝ => z.2.1) := contDiff_fst.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun z : Space n × ℝ × ℝ => z.2.2) := contDiff_snd.comp contDiff_snd
  unfold tubeMap normalPoint
  exact hr.contDiffOn.smul ((ha.cos.contDiffOn.smul hX).add (ha.sin.contDiffOn.smul hN))

theorem hasFDerivAt_tubeMap {y : Space n} (hy : y ∈ U) :
    HasFDerivAt (tubeMap N X) (frameMap N X y) (y, 0, 1) := by
  have hX : HasFDerivAt (fun z : Space n × ℝ × ℝ => X z.1)
      ((fderiv ℝ X y).comp (ContinuousLinearMap.fst ℝ _ _)) (y, 0, 1) :=
    (h.diffX hy).hasFDerivAt.comp _ hasFDerivAt_fst
  have hN : HasFDerivAt ((N ∘ X) ∘ (Prod.fst : Space n × ℝ × ℝ → Space n))
      ((fderiv ℝ (N ∘ X) y).comp (ContinuousLinearMap.fst ℝ _ _)) (y, 0, 1) :=
    (h.diffN hy).hasFDerivAt.comp _ hasFDerivAt_fst
  have ha : HasFDerivAt (fun z : Space n × ℝ × ℝ => z.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Space n) (ℝ × ℝ)))
      (y, 0, 1) := hasFDerivAt_fst.comp _ hasFDerivAt_snd
  have hr : HasFDerivAt (fun z : Space n × ℝ × ℝ => z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Space n) (ℝ × ℝ)))
      (y, 0, 1) := hasFDerivAt_snd.comp _ hasFDerivAt_snd
  have := hr.smul ((ha.cos.smul hX).add (ha.sin.smul hN))
  have e : tubeMap N X = ((fun z : Space n × ℝ × ℝ => z.2.2) •
      (((fun x : Space n × ℝ × ℝ => Real.cos x.2.1) • fun z : Space n × ℝ × ℝ => X z.1) +
        (fun x : Space n × ℝ × ℝ => Real.sin x.2.1) • (N ∘ X) ∘ Prod.fst)) := rfl
  rw [e]
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp [frameMap_apply]

theorem exists_frameEquiv {y : Space n} (hy : y ∈ U) :
    ∃ L : (Space n × ℝ × ℝ) ≃L[ℝ] Space (n + 2), (L : Space n × ℝ × ℝ →L[ℝ] Space (n + 2)) =
      frameMap N X y := by
  have hdim : Module.finrank ℝ (Space n × ℝ × ℝ) = Module.finrank ℝ (Space (n + 2)) := by
    simp [Module.finrank_prod]
  refine ⟨(LinearMap.linearEquivOfInjective (frameMap N X y).toLinearMap
    (h.frameMap_injective hy) hdim).toContinuousLinearEquiv, ?_⟩
  exact ContinuousLinearMap.ext fun z => rfl

theorem frameMap_surjective {y : Space n} (hy : y ∈ U) : Function.Surjective (frameMap N X y) := by
  obtain ⟨L, hL⟩ := h.exists_frameEquiv hy
  rw [← hL]
  exact L.surjective

/-- The local tube theorem for one chart. -/
theorem local_tube {y : Space n} (hy : y ∈ U) :
    ∃ ε > 0, ε < 1 ∧ Metric.ball y ε ⊆ U ∧ ∃ G : Space (n + 2) → Space n × ℝ × ℝ,
      InjOn (tubeMap N X) (Metric.ball y ε ×ˢ (Metric.ball 0 ε ×ˢ Metric.ball 1 ε)) ∧
      (∀ V ⊆ Metric.ball y ε ×ˢ (Metric.ball 0 ε ×ˢ Metric.ball 1 ε), IsOpen V →
        IsOpen (tubeMap N X '' V)) ∧
      (∀ z ∈ Metric.ball y ε ×ˢ (Metric.ball 0 ε ×ˢ Metric.ball 1 ε), G (tubeMap N X z) = z) ∧
      ContDiffOn ℝ ∞ G (tubeMap N X '' (Metric.ball y ε ×ˢ (Metric.ball 0 ε ×ˢ Metric.ball 1 ε))) := by
  obtain ⟨L, hL⟩ := h.exists_frameEquiv hy
  have hder : HasFDerivAt (tubeMap N X) (L : Space n × ℝ × ℝ →L[ℝ] Space (n + 2)) (y, 0, 1) := by
    rw [hL]; exact h.hasFDerivAt_tubeMap hy
  obtain ⟨W, hWo, hyW, hWU, hinj, himg, G, hG, hGc⟩ :=
    exists_open_inverse (h.isOpen.prod isOpen_univ) h.contDiffOn_tubeMap
      (show ((y, 0, 1) : Space n × ℝ × ℝ) ∈ U ×ˢ univ from ⟨hy, trivial⟩) L hder
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo _ hyW
  set ε := min δ (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hbox : Metric.ball y ε ×ˢ (Metric.ball 0 ε ×ˢ Metric.ball 1 ε) ⊆ W := by
    intro z hz
    apply hball
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨Metric.ball_subset_ball hεδ hz.1, Metric.ball_subset_ball hεδ hz.2.1,
      Metric.ball_subset_ball hεδ hz.2.2⟩
  refine ⟨ε, hε0, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, G, hinj.mono hbox,
    fun V hV hVo => himg V (hV.trans hbox) hVo, fun z hz => hG z (hbox hz),
    hGc.mono (image_mono hbox)⟩
  intro x hx
  have : ((x, 0, 1) : Space n × ℝ × ℝ) ∈ W := hbox ⟨hx, by simp [hε0], by simp [hε0]⟩
  exact (hWU this).1

end IsNormalChart

end Cartan.NormalTube
