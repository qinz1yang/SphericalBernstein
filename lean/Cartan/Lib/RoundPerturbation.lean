import Cartan.Lib.EuclidVarFirstVariation

/-!
Small compactly supported smooth perturbations of the identity of a Euclidean space are
admissible deformations in the sense of `Cartan.EuclidVar`, after a
linear reparametrization of time.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff NNReal
open Cartan.EuclidVar.Analysis.GeometricMeasure.FirstVariation

namespace Cartan.RoundVar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The partial derivative in space of a jointly smooth map is jointly continuous. -/
theorem continuous_fderiv_snd {k : WithTop ℕ∞} (hk : 1 ≤ k) {P : ℝ → E → E}
    (hP : ContDiff ℝ k (fun q : ℝ × E => P q.1 q.2)) :
    Continuous (fun q : ℝ × E => fderiv ℝ (P q.1) q.2) := by
  have : ContDiff ℝ 0 (fun q : ℝ × E => fderiv ℝ (P q.1) q.2) := by
    apply ContDiff.fderiv (m := k) (f := fun q : ℝ × E => P q.1) (g := fun q : ℝ × E => q.2)
    · exact hP.comp (contDiff_fst.fst.prodMk contDiff_snd)
    · exact contDiff_snd
    · simpa using hk
  exact this.continuous

/-- A uniform smallness of the space derivative for small times. -/
theorem exists_small_fderiv {k : WithTop ℕ∞} (hk : 1 ≤ k) {P : ℝ → E → E}
    (hP : ContDiff ℝ k (fun q : ℝ × E => P q.1 q.2))
    (hP0 : ∀ y, P 0 y = 0) {K : Set E} (hK : IsCompact K) (hPK : ∀ s y, y ∉ K → P s y = 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ s, |s| < δ → ∀ y, ‖fderiv ℝ (P s) y‖ < c := by
  have hcont := continuous_fderiv_snd hk hP
  have h0 : ∀ y, fderiv ℝ (P 0) y = 0 := by
    intro y
    have : P 0 = fun _ => 0 := funext hP0
    rw [this]
    simp
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖fderiv ℝ (P s) y‖ < c := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have : ContinuousAt (fun q : ℝ × E => fderiv ℝ (P q.1) q.2) (0, y) := hcont.continuousAt
    have hlt : ‖fderiv ℝ (P (0, y).1) (0, y).2‖ < c := by simp [h0, hc]
    exact (this.norm.eventually (gt_mem_nhds hlt))
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun s hs y => ?_⟩
  by_cases hy : y ∈ K
  · exact hδK (by simpa [Real.dist_eq] using hs) y hy
  · have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have hloc : P s =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hy] with z hz using hPK s z hz
    rw [hloc.fderiv_eq]
    simpa using hc

/-- A perturbation of the identity with derivative of norm at most `1/2` is a bijection with
invertible derivative. -/
theorem bijective_of_small_fderiv {Q : E → E} (hQ : Differentiable ℝ Q)
    (hsmall : ∀ y, ‖fderiv ℝ Q y‖ ≤ 1 / 2) :
    Function.Bijective (fun y => y + Q y) ∧
      ∀ y, Function.Bijective (fderiv ℝ (fun y => y + Q y) y) := by
  have hderiv : ∀ y, fderiv ℝ (fun y => y + Q y) y = ContinuousLinearMap.id ℝ E + fderiv ℝ Q y := by
    intro y
    exact ((hasFDerivAt_id y).add (hQ y).hasFDerivAt).fderiv
  have hlip : ∀ x y, ‖Q x - Q y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ => hQ z) (fun z _ => hsmall z)
      convex_univ (mem_univ y) (mem_univ x)
  constructor
  · let f' : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
    have happrox : ApproximatesLinearOn (fun y => y + Q y) (f' : E →L[ℝ] E) univ (1 / 2 : ℝ≥0) := by
      intro x _ y _
      have : (x + Q x) - (y + Q y) - (f' : E →L[ℝ] E) (x - y) = Q x - Q y := by
        simp [f']; abel
      rw [this]
      simpa using hlip x y
    have hN : ((1 / 2 : ℝ≥0)) < (‖((f'.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊)⁻¹ ∨ Subsingleton E := by
      rcases subsingleton_or_nontrivial E with h | h
      · exact Or.inr h
      · left
        have : ‖((f'.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊ = 1 := by
          simp [f']
        rw [this, inv_one]
        norm_num
    have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) < (‖((f'.symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊)⁻¹ :=
      hN.symm
    exact (happrox.toHomeomorph _ hc).bijective
  · intro y
    rw [hderiv]
    have hinj : Function.Injective (ContinuousLinearMap.id ℝ E + fderiv ℝ Q y) := by
      intro a b hab
      have h1 : a - b = -(fderiv ℝ Q y (a - b)) := by
        have h := hab
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply] at h
        apply eq_neg_of_add_eq_zero_left
        rw [map_sub, show a - b + (fderiv ℝ Q y a - fderiv ℝ Q y b) =
          (a + fderiv ℝ Q y a) - (b + fderiv ℝ Q y b) by abel, h, sub_self]
      have h2 : ‖a - b‖ ≤ 1 / 2 * ‖a - b‖ := by
        calc ‖a - b‖ = ‖-(fderiv ℝ Q y (a - b))‖ := by rw [← h1]
          _ = ‖fderiv ℝ Q y (a - b)‖ := norm_neg _
          _ ≤ ‖fderiv ℝ Q y‖ * ‖a - b‖ := (fderiv ℝ Q y).le_opNorm _
          _ ≤ 1 / 2 * ‖a - b‖ := by gcongr; exact hsmall y
      have h3 : ‖a - b‖ = 0 := by linarith [norm_nonneg (a - b)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h3)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Main construction: small perturbations give admissible deformations. -/
theorem admissible_of_perturbation {k : WithTop ℕ∞} (hk : 1 ≤ k) {P : ℝ → E → E}
    (hP : ContDiff ℝ k (fun q : ℝ × E => P q.1 q.2))
    (hP0 : ∀ y, P 0 y = 0) {K : Set E} (hK : IsCompact K) (hPK : ∀ s y, y ∉ K → P s y = 0) :
    ∃ ε > 0, ∀ r : ℕ∞, (r : WithTop ℕ∞) ≤ k →
      IsAdmissibleDeformation r univ K (fun t y => y + P (ε * t) y) ∧
      ∀ s, |s| < 2 * ε → Function.Bijective (fun y => y + P s y) ∧
        ∀ y, Function.Bijective (fderiv ℝ (fun y => y + P s y) y) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_fderiv hk hP hP0 hK hPK (c := 1 / 2) (by norm_num)
  have hdiff : ∀ s, Differentiable ℝ (P s) := fun s =>
    ((hP.comp (contDiff_const.prodMk contDiff_id)).differentiable (by
      intro h; rw [h] at hk; simp at hk))
  have hbij : ∀ s, |s| < δ → Function.Bijective (fun y => y + P s y) ∧
      ∀ y, Function.Bijective (fderiv ℝ (fun y => y + P s y) y) := fun s hs =>
    bijective_of_small_fderiv (hdiff s) (fun y => (hsmall s hs y).le)
  refine ⟨δ / 2, by positivity, fun r hr => ⟨⟨isOpen_univ, hK, subset_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ k (fun p : ℝ × E => P (δ / 2 * p.1) p.2) :=
      hP.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
    exact (contDiff_snd.add h1).of_le hr
  · intro x _
    simp [hP0]
  · intro t _ x hx
    simp [hPK _ x hx]
  · intro t ht
    have hs : |δ / 2 * t| < δ := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)]
      have : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
      nlinarith [abs_nonneg t]
    obtain ⟨hb, hd⟩ := hbij _ hs
    exact ⟨⟨mapsTo_univ _ _, hb.1.injOn, fun y _ => by
      obtain ⟨x, hx⟩ := hb.2 y; exact ⟨x, mem_univ _, hx⟩⟩, fun x _ => hd x⟩
  · intro s hs
    exact hbij s (by linarith)

end Cartan.RoundVar
