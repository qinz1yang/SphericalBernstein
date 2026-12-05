import Cartan.Lib.NormalTubeGlobal

/-!
Tube coordinates of a closed two-sided hypersurface of the round sphere, and the immersion
property of every parallel chart inside the tube.
-/

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

theorem fact_finrank_space (n : ℕ) : Fact (Module.finrank ℝ (Space (n + 2)) = n + 1 + 1) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_space

/-- The data of a uniform normal tube. -/
structure TubeData (S : Set (Cartan.Sphere (n + 1))) (N : Space (n + 2) → Space (n + 2)) (R : ℝ) :
    Prop where
  pos : 0 < R
  compact : IsCompact (inSpace S)
  sphere : ∀ p ∈ inSpace S, ‖p‖ = 1
  normal : ∀ p ∈ inSpace S, ‖N p‖ = 1 ∧ ⟪p, N p⟫_ℝ = 0
  uniq : ∀ p₁ ∈ inSpace S, ∀ p₂ ∈ inSpace S, ∀ a₁ a₂ : ℝ, |a₁| < R → |a₂| < R →
    normalPoint p₁ (N p₁) a₁ = normalPoint p₂ (N p₂) a₂ → p₁ = p₂ ∧ a₁ = a₂
  loc : ∀ r, 0 < r → r ≤ R → ∀ p ∈ inSpace S, ∀ a : ℝ, |a| < r →
    ∃ c : TubeChart (inSpace S) N, ∃ V : Set (Space (n + 2)),
      IsOpen V ∧ normalPoint p (N p) a ∈ V ∧ ContDiffOn ℝ ∞ c.G V ∧
      ∀ q ∈ V, ‖q‖ = 1 → (c.G q).1 ∈ Metric.ball c.y c.ε ∧ |(c.G q).2.1| < r ∧
        q = normalPoint (c.X (c.G q).1) (N (c.X (c.G q).1)) (c.G q).2.1

theorem sphere_of_mem {S : Set (Cartan.Sphere (n + 1))} {p : Space (n + 2)} (hp : p ∈ inSpace S) :
    ‖p‖ = 1 := by
  obtain ⟨q, _, rfl⟩ := hp
  simpa using q.2

theorem exists_tubeData {S : Set (Cartan.Sphere (n + 1))} {N : Space (n + 2) → Space (n + 2)}
    (hS : ClosedSurface n S) (hN : UnitNormal n (inSpace S) N) : ∃ R, TubeData S N R := by
  have hP : ∀ p ∈ inSpace S, ‖p‖ = 1 := fun p hp => sphere_of_mem hp
  obtain ⟨R, hR, huniq, hloc⟩ := tube_global hP (hS.2.1.image continuous_subtype_val)
    (hS.1.image _) hN hS.2.2
  have hnormP : ∀ p ∈ inSpace S, ‖N p‖ = 1 ∧ ⟪p, N p⟫_ℝ = 0 := by
    intro p hp
    obtain ⟨patch, hpatch⟩ := hS.2.2 p hp
    have := hN.2 p patch hpatch
    have h2 := this.2.1
    rw [hpatch.1] at h2
    exact ⟨this.1, h2⟩
  exact ⟨R, hR, hS.2.1.image continuous_subtype_val, hP, hnormP, huniq, hloc⟩

namespace TubeData

variable {S : Set (Cartan.Sphere (n + 1))} {N : Space (n + 2) → Space (n + 2)} {R : ℝ}
  (T : TubeData S N R)
include T

theorem mono {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : TubeData S N r := by
  refine ⟨hr, T.compact, T.sphere, T.normal, fun p₁ hp₁ p₂ hp₂ a₁ a₂ h₁ h₂ heq =>
    T.uniq p₁ hp₁ p₂ hp₂ a₁ a₂ (by linarith) (by linarith) heq, fun r' hr' hr'r => ?_⟩
  exact T.loc r' hr' (hr'r.trans hrR)

theorem norm_normalPoint {p : Space (n + 2)} (hp : p ∈ inSpace S) (a : ℝ) :
    ‖normalPoint p (N p) a‖ = 1 :=
  Cartan.NormalTube.norm_normalPoint (T.sphere p hp) (T.normal p hp).1 (T.normal p hp).2 a

omit T in
/-- The foot of a point of the tube. -/
def foot (S : Set (Cartan.Sphere (n + 1))) (N : Space (n + 2) → Space (n + 2)) (r : ℝ)
    (q : Cartan.Sphere (n + 1)) : Space (n + 2) :=
  open Classical in
  if hq : ∃ p ∈ inSpace S, ∃ a : ℝ, |a| < r ∧ q.val = normalPoint p (N p) a then hq.choose else 0

omit T in
/-- The signed distance of a point of the tube. -/
def height (S : Set (Cartan.Sphere (n + 1))) (N : Space (n + 2) → Space (n + 2)) (r : ℝ)
    (q : Cartan.Sphere (n + 1)) : ℝ :=
  open Classical in
  if hq : ∃ p ∈ inSpace S, ∃ a : ℝ, |a| < r ∧ q.val = normalPoint p (N p) a then
    hq.choose_spec.2.choose else 0

theorem foot_height {r : ℝ} (hrR : r ≤ R) {p : Space (n + 2)} (hp : p ∈ inSpace S) {a : ℝ}
    (ha : |a| < r) {q : Cartan.Sphere (n + 1)} (hq : q.val = normalPoint p (N p) a) :
    foot S N r q = p ∧ height S N r q = a := by
  have hex : ∃ p ∈ inSpace S, ∃ a : ℝ, |a| < r ∧ q.val = normalPoint p (N p) a := ⟨p, hp, a, ha, hq⟩
  unfold foot height
  rw [dif_pos hex, dif_pos hex]
  obtain ⟨hp', a', ha', hq'⟩ := hex.choose_spec
  have h1 := hex.choose_spec.2.choose_spec
  have := T.uniq _ hp' p hp _ a (by linarith [h1.1]) (by linarith) (h1.2.symm.trans hq)
  exact this

omit T in
theorem mem_region_iff {r : ℝ} {q : Cartan.Sphere (n + 1)} :
    q ∈ tubeRegion S N r ↔ ∃ p ∈ inSpace S, ∃ a : ℝ, |a| < r ∧ q.val = normalPoint p (N p) a :=
  Iff.rfl

omit T in
theorem foot_mem {r : ℝ} {q : Cartan.Sphere (n + 1)} (hq : q ∈ tubeRegion S N r) :
    foot S N r q ∈ inSpace S ∧ |height S N r q| < r ∧
      q.val = normalPoint (foot S N r q) (N (foot S N r q)) (height S N r q) := by
  have hq' : ∃ p ∈ inSpace S, ∃ a : ℝ, |a| < r ∧ q.val = normalPoint p (N p) a := hq
  unfold foot height
  rw [dif_pos hq', dif_pos hq']
  exact ⟨hq'.choose_spec.1, hq'.choose_spec.2.choose_spec.1, hq'.choose_spec.2.choose_spec.2⟩

/-- Local smooth representatives of foot and height near a point of the tube. -/
theorem local_rep {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {q : Cartan.Sphere (n + 1)}
    (hq : q ∈ tubeRegion S N r) :
    ∃ c : TubeChart (inSpace S) N, ∃ V : Set (Space (n + 2)), IsOpen V ∧ q.val ∈ V ∧
      ContDiffOn ℝ ∞ c.G V ∧ (∀ x ∈ V, (c.G x).1 ∈ Metric.ball c.y c.ε) ∧
      ∀ q' : Cartan.Sphere (n + 1), q'.val ∈ V → q' ∈ tubeRegion S N r ∧
        foot S N r q' = c.X (c.G q'.val).1 ∧ height S N r q' = (c.G q'.val).2.1 := by
  obtain ⟨p, hp, a, ha, hqa⟩ := hq
  obtain ⟨c, V, hVo, hpV, hGV, hV⟩ := T.loc r hr hrR p hp a ha
  -- restrict to the points whose `G`-foot lies in the ball
  set V' := V ∩ (fun x => (c.G x).1) ⁻¹' Metric.ball c.y c.ε
  have hcont : ContinuousOn (fun x => (c.G x).1) V := continuous_fst.comp_continuousOn hGV.continuousOn
  have hV'o : IsOpen V' := hcont.isOpen_inter_preimage hVo Metric.isOpen_ball
  have hqV : q.val ∈ V := hqa ▸ hpV
  have hq1 : ‖q.val‖ = 1 := by simpa using q.2
  refine ⟨c, V', hV'o, ⟨hqV, (hV _ hqV hq1).1⟩, hGV.mono inter_subset_left, fun x hx => hx.2,
    fun q' hq' => ?_⟩
  have hq'1 : ‖q'.val‖ = 1 := by simpa using q'.2
  obtain ⟨hb, hh, heq⟩ := hV _ hq'.1 hq'1
  have hmem : c.X (c.G q'.val).1 ∈ inSpace S := c.chart.mem (c.ball_sub hb)
  refine ⟨⟨_, hmem, _, hh, heq⟩, ?_⟩
  exact T.foot_height hrR hmem hh heq

theorem isOpen_region {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : IsOpen (tubeRegion S N r) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨c, V, hVo, hqV, _, _, hV⟩ := T.local_rep hr hrR hq
  exact Filter.mem_of_superset ((hVo.preimage continuous_subtype_val).mem_nhds hqV)
    fun q' hq' => (hV q' hq').1

omit T in
theorem contMDiffAt_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cartan.Sphere (n + 1) → E} {F : Space (n + 2) → E} {q : Cartan.Sphere (n + 1)}
    (hF : ContDiffAt ℝ ∞ F q.val) (hfF : ∀ᶠ q' in 𝓝 q, f q' = F q'.val) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ f q := by
  have h1 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, E) ∞ (F ∘ Subtype.val) q :=
    hF.contMDiffAt.comp q (contMDiff_coe_sphere.contMDiffAt)
  exact h1.congr_of_eventuallyEq hfF

theorem tubeCoordinates {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) : TubeCoordinates S N r := by
  refine ⟨T.isOpen_region hr hrR, foot S N r, height S N r, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨c, V, hVo, hqV, hGV, hball, hV⟩ := T.local_rep hr hrR hq
    refine (contMDiffAt_of_local (F := fun x => c.X (c.G x).1) ?_ ?_).contMDiffWithinAt
    · have hG : ContDiffAt ℝ ∞ c.G q.val := hGV.contDiffAt (hVo.mem_nhds hqV)
      exact (c.chart.contDiffAt_X (c.ball_sub (hball _ hqV))).comp q.val (contDiffAt_fst.comp q.val hG)
    · filter_upwards [(hVo.preimage continuous_subtype_val).mem_nhds hqV] with q' hq'
      exact (hV q' hq').2.1
  · intro q hq
    obtain ⟨c, V, hVo, hqV, hGV, hball, hV⟩ := T.local_rep hr hrR hq
    refine (contMDiffAt_of_local (F := fun x => (c.G x).2.1) ?_ ?_).contMDiffWithinAt
    · have hG : ContDiffAt ℝ ∞ c.G q.val := hGV.contDiffAt (hVo.mem_nhds hqV)
      exact contDiffAt_fst.comp q.val (contDiffAt_snd.comp q.val hG)
    · filter_upwards [(hVo.preimage continuous_subtype_val).mem_nhds hqV] with q' hq'
      exact (hV q' hq').2.2
  · intro p hp a ha q hq
    exact T.foot_height hrR hp ha hq

/-- Every parallel chart inside the tube is an immersion. -/
theorem immersion {X : Space n → Space (n + 2)} {U : Set (Space n)}
    (hX : IsNormalChart (inSpace S) N X U) {y : Space n} (hy : y ∈ U) {a : ℝ} (ha : |a| < R)
    (v : Space n) (hv : Real.cos a • fderiv ℝ X y v + Real.sin a • fderiv ℝ (N ∘ X) y v = 0) :
    v = 0 := by
  obtain ⟨c, V, hVo, hpV, hGV, hV⟩ := T.loc R T.pos le_rfl (X y) (hX.mem hy) a ha
  set F : Space (n + 2) → Space (n + 2) := fun x => c.X (c.G x).1
  set g : Space n → Space (n + 2) := fun x => normalPoint (X x) (N (X x)) a
  have hgV : g y ∈ V := hpV
  have hg1 : ‖g y‖ = 1 := hX.norm_normalPoint_chart hy a
  have hG : ContDiffAt ℝ ∞ c.G (g y) := hGV.contDiffAt (hVo.mem_nhds hgV)
  have hF : ContDiffAt ℝ ∞ F (g y) :=
    (c.chart.contDiffAt_X (c.ball_sub (hV _ hgV hg1).1)).comp (g y) (contDiffAt_fst.comp (g y) hG)
  have hgd : HasFDerivAt g (Real.cos a • fderiv ℝ X y + Real.sin a • fderiv ℝ (N ∘ X) y) y := by
    have := ((hX.diffX hy).hasFDerivAt.const_smul (Real.cos a)).add
      ((hX.diffN hy).hasFDerivAt.const_smul (Real.sin a))
    exact this
  have hev : ∀ᶠ x in 𝓝 y, F (g x) = X x := by
    have hgc : ContinuousAt g y := hgd.continuousAt
    filter_upwards [hgc.preimage_mem_nhds (hVo.mem_nhds hgV), hX.eventually_mem hy] with x hx hxU
    have hx1 : ‖g x‖ = 1 := hX.norm_normalPoint_chart hxU a
    obtain ⟨hb, hh, heq⟩ := hV _ hx hx1
    have hmem : c.X (c.G (g x)).1 ∈ inSpace S := c.chart.mem (c.ball_sub hb)
    exact (T.uniq _ hmem _ (hX.mem hxU) _ a hh ha (heq.symm.trans rfl)).1
  have hcomp := (hF.differentiableAt (by simp)).hasFDerivAt.comp y hgd
  have hX' : HasFDerivAt X (fderiv ℝ X y) y := (hX.diffX hy).hasFDerivAt
  have huniq := hX'.unique (hcomp.congr_of_eventuallyEq (hev.mono fun x hx => hx.symm))
  have : fderiv ℝ X y v = 0 := by
    rw [huniq]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply]
    rw [hv, map_zero]
  exact hX.injective_fderiv hy (by rw [this, map_zero])

end TubeData

end Cartan.NormalTube
