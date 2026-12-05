import Cartan.Lib.NormalTubeInverse

/-!
Fiber diffeomorphisms of the real line: for a smooth cutoff `χ` with `χ 0 = 1` supported in
`|a| < R / 2`, the maps `a ↦ a + c χ a` with `|c|` small are increasing diffeomorphisms equal to the
identity for `|a| ≥ R / 2`, and their inverses depend smoothly on `(c, b)`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.NormalTube

/-- A cutoff function with bounded derivative. -/
theorem exists_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ (∀ a, R / 2 ≤ |a| → χ a = 0) ∧
      (∀ a, 0 ≤ χ a ∧ χ a ≤ 1) ∧ ∃ M, 0 ≤ M ∧ ∀ a, |deriv χ a| ≤ M := by
  let b : ContDiffBump (0 : ℝ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hcd : ContDiff ℝ ∞ b := b.contDiff
  have hcont : Continuous (deriv b) := hcd.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support b.hasCompactSupport.deriv
  refine ⟨b, hcd, b.one_of_mem_closedBall (by simp; positivity), fun a ha => b.zero_of_le_dist
    (by simpa [Real.dist_eq] using ha), fun a => ⟨b.nonneg, b.le_one⟩, max M 0, le_max_right _ _,
    fun a => ?_⟩
  have := hM a
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- The fiber map. -/
def fiberMap (χ : ℝ → ℝ) (c a : ℝ) : ℝ := a + c * χ a

/-- The admissible size of the parameter. -/
def fiberRadius (R M : ℝ) : ℝ := min (R / 4) (1 / (2 * (M + 1)))

section

variable {χ : ℝ → ℝ} {R M : ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
  (hχR : ∀ a, R / 2 ≤ |a| → χ a = 0) (hχ01 : ∀ a, 0 ≤ χ a ∧ χ a ≤ 1) (hM : 0 ≤ M)
  (hMb : ∀ a, |deriv χ a| ≤ M) (hR : 0 < R)

include hχ in
theorem contDiff_fiberMap : ContDiff ℝ ∞ (fun z : ℝ × ℝ => fiberMap χ z.1 z.2) := by
  unfold fiberMap
  exact contDiff_snd.add (contDiff_fst.mul (hχ.comp contDiff_snd))

include hχ0 in
theorem fiberMap_zero (c : ℝ) : fiberMap χ c 0 = c := by simp [fiberMap, hχ0]

include hχR in
theorem fiberMap_far (c a : ℝ) (ha : R / 2 ≤ |a|) : fiberMap χ c a = a := by
  simp [fiberMap, hχR a ha]

theorem fiberRadius_pos (hR : 0 < R) (hM : 0 ≤ M) : 0 < fiberRadius R M := by
  unfold fiberRadius; apply lt_min <;> positivity

include hχ hMb hM in
theorem deriv_fiberMap_ge {c : ℝ} (hc : |c| < fiberRadius R M) (a : ℝ) :
    HasDerivAt (fiberMap χ c) (1 + c * deriv χ a) a ∧ 1 / 2 ≤ 1 + c * deriv χ a := by
  have hd : HasDerivAt χ (deriv χ a) a := (hχ.differentiable (by simp) a).hasDerivAt
  refine ⟨by unfold fiberMap; exact (hasDerivAt_id' a).add (hd.const_mul c), ?_⟩
  have h1 : |c| < 1 / (2 * (M + 1)) := lt_of_lt_of_le hc (min_le_right _ _)
  have h2 : |c * deriv χ a| ≤ |c| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMb a) (abs_nonneg c)
  have h3 : |c| * M ≤ 1 / 2 := by
    have hpos : 0 < 2 * (M + 1) := by positivity
    have : |c| * (2 * (M + 1)) < 1 := by
      have := (lt_div_iff₀ hpos).mp h1; linarith
    nlinarith [abs_nonneg c]
  have := neg_abs_le (c * deriv χ a)
  linarith

include hχ hMb hM in
theorem strictMono_fiberMap {c : ℝ} (hc : |c| < fiberRadius R M) : StrictMono (fiberMap χ c) := by
  apply strictMono_of_deriv_pos
  intro a
  obtain ⟨hd, hge⟩ := deriv_fiberMap_ge hχ hM hMb hc a
  rw [hd.deriv]; linarith

include hχ hχR hR in
theorem surjective_fiberMap (c : ℝ) : Function.Surjective (fiberMap χ c) := by
  intro b
  by_cases hb : R / 2 ≤ |b|
  · exact ⟨b, fiberMap_far hχR c b hb⟩
  · push_neg at hb
    have hcont : Continuous (fiberMap χ c) := by
      unfold fiberMap; exact continuous_id.add (continuous_const.mul hχ.continuous)
    have hlo : fiberMap χ c (-(R / 2)) = -(R / 2) :=
      fiberMap_far hχR c _ (by rw [abs_neg, abs_of_pos (by positivity)])
    have hhi : fiberMap χ c (R / 2) = R / 2 :=
      fiberMap_far hχR c _ (by rw [abs_of_pos (by positivity)])
    have hmem : b ∈ Icc (fiberMap χ c (-(R / 2))) (fiberMap χ c (R / 2)) := by
      rw [hlo, hhi]; constructor <;> linarith [abs_lt.mp hb]
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by linarith) hcont.continuousOn hmem
    exact ⟨a, ha⟩

include hχR hχ01 in
theorem abs_fiberMap_lt {c : ℝ} (hc : |c| < R / 4) {a : ℝ} (ha : |a| < R) :
    |fiberMap χ c a| < R := by
  by_cases h : R / 2 ≤ |a|
  · rw [fiberMap_far hχR c a h]; exact ha
  · push_neg at h
    unfold fiberMap
    have : |c * χ a| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg (hχ01 a).1]
      exact mul_le_of_le_one_right (abs_nonneg c) (hχ01 a).2
    calc |a + c * χ a| ≤ |a| + |c * χ a| := abs_add_le _ _
      _ < R := by linarith

/-- The inverse fiber map. -/
def fiberInv (χ : ℝ → ℝ) (c b : ℝ) : ℝ := Function.invFun (fiberMap χ c) b

include hχ hχR hR in
theorem fiberMap_fiberInv (c b : ℝ) : fiberMap χ c (fiberInv χ c b) = b :=
  Function.invFun_eq (surjective_fiberMap hχ hχR hR c b)

include hχ hMb hM in
theorem fiberInv_fiberMap {c : ℝ} (hc : |c| < fiberRadius R M) (a : ℝ) :
    fiberInv χ c (fiberMap χ c a) = a :=
  Function.leftInverse_invFun (strictMono_fiberMap hχ hM hMb hc).injective a

include hχ hχR hR hMb hM in
theorem fiberInv_far {c : ℝ} (hc : |c| < fiberRadius R M) (b : ℝ) (hb : R / 2 ≤ |b|) :
    fiberInv χ c b = b := by
  conv_lhs => rw [← fiberMap_far hχR c b hb]
  exact fiberInv_fiberMap hχ hM hMb hc b

include hχ hχR hR hMb hM hχ01 in
theorem abs_fiberInv_lt {c : ℝ} (hc : |c| < fiberRadius R M) {b : ℝ} (hb : |b| < R) :
    |fiberInv χ c b| < R := by
  by_cases h : R / 2 ≤ |b|
  · rw [fiberInv_far hχ hχR hM hMb hR hc b h]; exact hb
  · push_neg at h
    -- the inverse maps `[-R/2, R/2]` into itself by monotonicity
    set a := fiberInv χ c b
    have hmono := strictMono_fiberMap hχ hM hMb hc
    have hfa : fiberMap χ c a = b := fiberMap_fiberInv hχ hχR hR c b
    have hlo : fiberMap χ c (-(R / 2)) = -(R / 2) :=
      fiberMap_far hχR c _ (by rw [abs_neg, abs_of_pos (by positivity)])
    have hhi : fiberMap χ c (R / 2) = R / 2 :=
      fiberMap_far hχR c _ (by rw [abs_of_pos (by positivity)])
    have h1 : a < R / 2 := by
      by_contra hc'
      push_neg at hc'
      have := hmono.monotone hc'
      rw [hhi, hfa] at this
      linarith [abs_lt.mp h]
    have h2 : -(R / 2) < a := by
      by_contra hc'
      push_neg at hc'
      have := hmono.monotone hc'
      rw [hlo, hfa] at this
      linarith [abs_lt.mp h]
    rw [abs_lt]; constructor <;> linarith

include hχ hχR hR hMb hM in
theorem contDiffOn_fiberInv :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => fiberInv χ z.1 z.2)
      (Ioo (-fiberRadius R M) (fiberRadius R M) ×ˢ (univ : Set ℝ)) := by
  set U := Ioo (-fiberRadius R M) (fiberRadius R M) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  set Gm : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, fiberMap χ z.1 z.2)
  have hGm : ContDiff ℝ ∞ Gm := contDiff_fst.prodMk (contDiff_fiberMap hχ)
  have hmemU : ∀ z ∈ U, |z.1| < fiberRadius R M := fun z hz => abs_lt.mpr hz.1
  have hder : ∀ z ∈ U, ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt Gm (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := by
    intro z hz
    have hdiff : DifferentiableAt ℝ Gm z := (hGm.differentiable (by simp)) z
    have hinj : Function.Injective (fderiv ℝ Gm z) := by
      -- compute the derivative on the two axes
      obtain ⟨hdφ, hge⟩ := deriv_fiberMap_ge hχ hM hMb (hmemU z hz) z.2
      have hχd : HasDerivAt χ (deriv χ z.2) z.2 := (hχ.differentiable (by simp) z.2).hasDerivAt
      have hfd := (hasFDerivAt_fst (p := z)).prodMk ((hasFDerivAt_snd (p := z)).add
        ((hasFDerivAt_fst (p := z)).mul (hχd.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))))
      have hfd' : HasFDerivAt Gm _ z := hfd
      rw [hfd'.fderiv]
      intro w w' hww
      have h1 := congrArg Prod.fst hww
      have h2 := congrArg Prod.snd hww
      simp at h1 h2
      have : (w.2 - w'.2) * (1 + z.1 * deriv χ z.2) = 0 := by
        rw [h1] at h2; linear_combination h2
      have hne : (1 + z.1 * deriv χ z.2) ≠ 0 := by linarith
      have h3 : w.2 = w'.2 := by
        have := (mul_eq_zero.mp this).resolve_right hne; linarith
      exact Prod.ext h1 h3
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (ℝ × ℝ) := rfl
    refine ⟨(LinearMap.linearEquivOfInjective (fderiv ℝ Gm z).toLinearMap hinj
      hdim).toContinuousLinearEquiv, ?_⟩
    have : ((LinearMap.linearEquivOfInjective (fderiv ℝ Gm z).toLinearMap hinj
      hdim).toContinuousLinearEquiv : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ Gm z :=
      ContinuousLinearMap.ext fun w => rfl
    rw [this]; exact hdiff.hasFDerivAt
  have hg : ∀ z ∈ U, (fun w : ℝ × ℝ => (w.1, fiberInv χ w.1 w.2)) (Gm z) = z := by
    intro z hz
    simp only [Gm]
    rw [fiberInv_fiberMap hχ hM hMb (hmemU z hz)]
  obtain ⟨_, hc⟩ := contDiffOn_inverse_of_injOn (g := fun w : ℝ × ℝ => (w.1, fiberInv χ w.1 w.2)) hU
    hGm.contDiffOn hder hg
  have himg : Gm '' U = U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨hz.1, trivial⟩
    · intro hw
      obtain ⟨a, ha⟩ := surjective_fiberMap hχ hχR hR w.1 w.2
      exact ⟨(w.1, a), ⟨hw.1, trivial⟩, by simp [Gm, ha]⟩
  rw [himg] at hc
  exact contDiff_snd.comp_contDiffOn hc

end

end Cartan.NormalTube
