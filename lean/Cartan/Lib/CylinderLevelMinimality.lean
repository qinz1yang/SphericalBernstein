import Cartan.Lib.CylinderLevelTraceMain
import Cartan.Lib.SubmersionLevelCharts

/-!
The lifted level of a regular cylinder level is a regular hypersurface of the round sphere,
and it is minimal exactly when `levelTrace + drift · ∂ₜ equation` vanishes on the level.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

lemma lifted_level_regular (k : ℕ) {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain)
    (hgrad : ∀ point ∈ levels domain equation, productGradient equation point ≠ 0) :
    Regular (k + 4) (liftedLevel k domain equation) := by
  let Φ : Space (k + 6) → ℝ × ℝ := fun z => (‖z‖ ^ 2 - 1, liftDefining k equation z)
  have hdim : (k + 4) + Module.finrank ℝ (ℝ × ℝ) = k + 6 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hΦ : ContDiffOn ℝ ∞ Φ (liftDomain k domain) := by
    intro z hz
    exact ((((contDiff_norm_sq ℝ).sub contDiff_const).contDiffAt).prodMk
      (contDiffAt_liftDefining hdom hsm hz)).contDiffWithinAt
  refine regular_of_submersion hdim (liftedLevel k domain equation) (liftDomain k domain)
    (isOpen_liftDomain k hdom) Φ hΦ ?_ ?_
  · intro z hz
    obtain ⟨hz1, hza, hzx, hzd, hzG⟩ := (mem_liftedLevel_iff z).1 hz
    have hzU : z ∈ liftDomain k domain := ⟨hza, hzx, hzd⟩
    refine ⟨hzU, ?_, ?_⟩
    · simp [Φ, hz1, hzG]
    · obtain ⟨point, hpt, dir, hdir, rfl⟩ := hz
      have hp : appendReal (horizontal point) (axial point) ∈ domain := by
        rw [appendReal_horizontal_axial]; exact hpt.1
      have hpg : productGradient equation (appendReal (horizontal point) (axial point)) ≠ 0 := by
        rw [appendReal_horizontal_axial]; exact hgrad point hpt
      obtain ⟨hfd, hg0, hgy, -⟩ := lift_trace_identity (dim := k) hdom hsm hpt.2.1 hpt.2.2.1 hdir hp hpg
      set grad := liftAdjoint k (axial point) (horizontal point) dir
        (gradVec equation (appendReal (horizontal point) (axial point)))
      set y := location (axial point) (horizontal point) dir
      have hGd : DifferentiableAt ℝ (liftDefining k equation) y :=
        (contDiffAt_liftDefining hdom hsm hzU).differentiableAt (by simp)
      have hd : HasFDerivAt Φ ((2 • innerSL ℝ y).prod (fderiv ℝ (liftDefining k equation) y)) y :=
        ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1).prodMk hGd.hasFDerivAt
      rw [hd.fderiv]
      apply LinearMap.range_eq_top.2
      intro w
      have hgpos : 0 < ‖grad‖ := norm_pos_iff.2 hg0
      refine ⟨(w.1 / 2) • y + (w.2 / ‖grad‖ ^ 2) • grad, ?_⟩
      have hyy : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz1]; norm_num
      ext
      · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_add_right,
          real_inner_smul_right, hyy, real_inner_comm grad y, hgy]
        ring
      · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, hfd,
          inner_add_right, real_inner_smul_right, hgy, real_inner_self_eq_norm_sq]
        field_simp
        try ring
  · intro z hzU hΦz
    have h1 : ‖z‖ ^ 2 - 1 = 0 := congrArg Prod.fst hΦz
    have h2 : liftDefining k equation z = 0 := congrArg Prod.snd hΦz
    have hz1 : ‖z‖ = 1 := by
      have h0 := norm_nonneg z
      nlinarith
    exact (mem_liftedLevel_iff z).2 ⟨hz1, hzU.1, hzU.2.1, hzU.2.2, h2⟩

/-- The mean curvature of any patch of the lifted level, against any unit normal. -/
lemma lifted_mean_formula (k : ℕ) {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain)
    (hgrad : ∀ point ∈ levels domain equation, productGradient equation point ≠ 0)
    {point : Space 7} (hpt : point ∈ levels domain equation) {dir : Space k} (hdir : ‖dir‖ = 1)
    (patch : Patch (k + 4) (k + 6))
    (hAt : patch.At (liftedLevel k domain equation) (location (axial point) (horizontal point) dir))
    (normal : Space (k + 6)) (hn : NormalAt patch normal) :
    ∃ c : ℝ, c ≠ 0 ∧ mean patch.chart patch.base normal =
      c * (levelTrace equation point + drift k (axial point) * first equation point (Fin.last 6)) := by
  obtain ⟨hcb, D, hbD, hDopen, hcont, hinj, -, N, -, himg⟩ := hAt
  have hmapS : ∀ b ∈ D, patch.chart b ∈ liftedLevel k domain equation := by
    intro b hb
    have : patch.chart b ∈ patch.chart '' D := ⟨b, hb, rfl⟩
    rw [himg] at this
    exact this.1
  have hDn : D ∈ 𝓝 patch.base := hDopen.mem_nhds hbD
  have hX : ContDiffAt ℝ 2 patch.chart patch.base :=
    ((hcont.contDiffAt hDn).of_le (by simp))
  have hsph : ∀ᶠ b in 𝓝 patch.base, ‖patch.chart b‖ = 1 := by
    filter_upwards [hDn] with b hb
    exact ((mem_liftedLevel_iff _).1 (hmapS b hb)).1
  have hGX : ∀ᶠ b in 𝓝 patch.base, liftDefining k equation (patch.chart b) = 0 := by
    filter_upwards [hDn] with b hb
    exact ((mem_liftedLevel_iff _).1 (hmapS b hb)).2.2.2.2
  have hp : appendReal (horizontal point) (axial point) ∈ domain := by
    rw [appendReal_horizontal_axial]; exact hpt.1
  have hpg : productGradient equation (appendReal (horizontal point) (axial point)) ≠ 0 := by
    rw [appendReal_horizontal_axial]; exact hgrad point hpt
  obtain ⟨hfd, hg0, hgy, htrace⟩ :=
    lift_trace_identity (dim := k) hdom hsm hpt.2.1 hpt.2.2.1 hdir hp hpg
  rw [appendReal_horizontal_axial] at hfd hg0 hgy htrace
  have hyS := location_mem_level hpt hdir
  obtain ⟨_, hya, hyx, hyd, _⟩ := (mem_liftedLevel_iff _).1 hyS
  have hG : ContDiffAt ℝ 2 (liftDefining k equation) (patch.chart patch.base) := by
    rw [hcb]
    exact (contDiffAt_liftDefining hdom hsm ⟨hya, hyx, hyd⟩).of_le (by simp)
  rw [← hcb] at hfd hgy htrace
  obtain ⟨s, hs, hmean⟩ := mean_eq_hessian_trace' (m := k + 4) (N := k + 6) rfl patch.chart
    patch.base hX (hinj _ hbD) hsph (liftDefining k equation) hG hGX _ hfd hg0 hgy normal hn
  refine ⟨-(s / ‖liftAdjoint k (axial point) (horizontal point) dir (gradVec equation point)‖) *
    Real.cosh (axial point) ^ 2, ?_, ?_⟩
  · have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hgn : 0 < ‖liftAdjoint k (axial point) (horizontal point) dir (gradVec equation point)‖ :=
      norm_pos_iff.2 hg0
    exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hs0 hgn.ne'))
      (pow_ne_zero 2 (Real.cosh_pos _).ne')
  · rw [hmean, htrace]
    ring

lemma lifted_normal (k : ℕ) {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    (hdom : IsOpen domain) (hsm : ContDiffOn ℝ smoothOrder equation domain)
    (hgrad : ∀ point ∈ levels domain equation, productGradient equation point ≠ 0)
    {point : Space 7} (hpt : point ∈ levels domain equation) {dir : Space k} (hdir : ‖dir‖ = 1)
    (patch : Patch (k + 4) (k + 6))
    (hAt : patch.At (liftedLevel k domain equation) (location (axial point) (horizontal point) dir)) :
    ∃ normal, NormalAt patch normal := by
  obtain ⟨hcb, D, hbD, hDopen, hcont, -, -, N, -, himg⟩ := hAt
  have hmapS : ∀ b ∈ D, patch.chart b ∈ liftedLevel k domain equation := by
    intro b hb
    have : patch.chart b ∈ patch.chart '' D := ⟨b, hb, rfl⟩
    rw [himg] at this
    exact this.1
  have hDn : D ∈ 𝓝 patch.base := hDopen.mem_nhds hbD
  have hX : ContDiffAt ℝ 2 patch.chart patch.base :=
    ((hcont.contDiffAt hDn).of_le (by simp))
  have hGX : ∀ᶠ b in 𝓝 patch.base, liftDefining k equation (patch.chart b) = 0 := by
    filter_upwards [hDn] with b hb
    exact ((mem_liftedLevel_iff _).1 (hmapS b hb)).2.2.2.2
  have hp : appendReal (horizontal point) (axial point) ∈ domain := by
    rw [appendReal_horizontal_axial]; exact hpt.1
  have hpg : productGradient equation (appendReal (horizontal point) (axial point)) ≠ 0 := by
    rw [appendReal_horizontal_axial]; exact hgrad point hpt
  obtain ⟨hfd, hg0, hgy, -⟩ :=
    lift_trace_identity (dim := k) hdom hsm hpt.2.1 hpt.2.2.1 hdir hp hpg
  rw [appendReal_horizontal_axial] at hfd hg0 hgy
  have hyS := location_mem_level hpt hdir
  obtain ⟨_, hya, hyx, hyd, _⟩ := (mem_liftedLevel_iff _).1 hyS
  have hG : ContDiffAt ℝ 2 (liftDefining k equation) (patch.chart patch.base) := by
    rw [hcb]
    exact (contDiffAt_liftDefining hdom hsm ⟨hya, hyx, hyd⟩).of_le (by simp)
  rw [← hcb] at hfd hgy
  set grad := liftAdjoint k (axial point) (horizontal point) dir (gradVec equation point)
  have hgpos : 0 < ‖grad‖ := norm_pos_iff.2 hg0
  obtain ⟨hfirst, -⟩ := defining_orders' patch.chart patch.base hX (liftDefining k equation) hG hGX
  refine ⟨‖grad‖⁻¹ • grad, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  · rw [real_inner_smul_right, real_inner_comm, hgy, mul_zero]
  · intro i
    rw [real_inner_smul_right, real_inner_comm, ← hfd, hfirst i, mul_zero]

theorem lifted_level_equation (k : ℕ) (hk : 1 ≤ k) {domain : Set (Space 7)}
    {equation : Space 7 → ℝ} (hdom : IsOpen domain)
    (hsm : ContDiffOn ℝ smoothOrder equation domain)
    (hgrad : ∀ point ∈ levels domain equation, productGradient equation point ≠ 0) :
    Regular (k + 4) (liftedLevel k domain equation) ∧
      (Cartan.Round.Minimal (k + 4) (liftedLevel k domain equation) ↔
        ∀ point ∈ levels domain equation,
          levelTrace equation point + drift k (axial point) * first equation point (Fin.last 6) = 0) := by
  have hreg := lifted_level_regular k hdom hsm hgrad
  refine ⟨hreg, ?_, ?_⟩
  · intro hmin point hpt
    let dir : Space k := axis ⟨0, hk⟩
    have hdir : ‖dir‖ = 1 := by simp [dir, axis]
    have hyS := location_mem_level hpt hdir
    obtain ⟨patch, hAt⟩ := hreg _ hyS
    obtain ⟨normal, hn⟩ := lifted_normal k hdom hsm hgrad hpt hdir patch hAt
    obtain ⟨c, hc, hmean⟩ := lifted_mean_formula k hdom hsm hgrad hpt hdir patch hAt normal hn
    have h0 := hmin _ patch hAt normal hn
    rw [hmean] at h0
    exact (mul_eq_zero.1 h0).resolve_left hc
  · intro hlev y patch hAt normal hn
    have hyS : y ∈ liftedLevel k domain equation := by
      obtain ⟨hcb, D, hbD, -, -, -, -, N, -, himg⟩ := hAt
      have : patch.chart patch.base ∈ patch.chart '' D := ⟨patch.base, hbD, rfl⟩
      rw [himg, hcb] at this
      exact this.1
    obtain ⟨point, hpt, dir, hdir, rfl⟩ := hyS
    obtain ⟨c, -, hmean⟩ := lifted_mean_formula k hdom hsm hgrad hpt hdir patch hAt normal hn
    rw [hmean, hlev point hpt, mul_zero]

end Cartan.Cylinder
