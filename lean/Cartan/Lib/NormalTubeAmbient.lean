import Cartan.Lib.NormalTubeCoords
import Cartan.Lib.NormalTubeFiber

/-!
Small normal graphs over a closed two-sided hypersurface of the round sphere are images of the
hypersurface under global diffeomorphisms of the sphere (moving along the normal geodesics of
the tube by a cut-off fiber diffeomorphism).
-/

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

attribute [local instance] fact_finrank_space

theorem contDiffAt_normalPoint {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m : ℕ}
    {A B : E' → Space m} {θ : E' → ℝ} {x₀ : E'} (hA : ContDiffAt ℝ ∞ A x₀)
    (hB : ContDiffAt ℝ ∞ B x₀) (hθ : ContDiffAt ℝ ∞ θ x₀) :
    ContDiffAt ℝ ∞ (fun x => normalPoint (A x) (B x) (θ x)) x₀ := by
  unfold normalPoint
  exact ((Real.contDiff_cos.contDiffAt.comp x₀ hθ).smul hA).add
    ((Real.contDiff_sin.contDiffAt.comp x₀ hθ).smul hB)

namespace TubeData

variable {S : Set (Cartan.Sphere (n + 1))} {N : Space (n + 2) → Space (n + 2)} {R : ℝ}
  (T : TubeData S N R)
include T

theorem continuousOn_normal : ContinuousOn N (inSpace S) := by
  intro p hp
  obtain ⟨c, V, hVo, hpV, hGV, hV⟩ := T.loc R T.pos le_rfl p hp 0 (by simp [T.pos])
  have hp0 : normalPoint p (N p) 0 = p := by simp [normalPoint]
  rw [hp0] at hpV
  have hG : ContinuousAt c.G p := (hGV.contDiffAt (hVo.mem_nhds hpV)).continuousAt
  have hball := (hV p hpV (T.sphere p hp)).1
  have hNX : ContinuousAt (N ∘ c.X) (c.G p).1 :=
    (c.chart.contDiffAt_N (c.ball_sub hball)).continuousAt
  have hcomp : ContinuousAt (fun x => (N ∘ c.X) (c.G x).1) p :=
    ContinuousAt.comp (g := N ∘ c.X) (f := fun x => (c.G x).1) hNX hG.fst
  have key : ∀ p' ∈ inSpace S ∩ V, N p' = (N ∘ c.X) (c.G p').1 := by
    rintro p' ⟨hp', hp'V⟩
    obtain ⟨hb, hh, heq⟩ := hV p' hp'V (T.sphere p' hp')
    have hmem := c.chart.mem (c.ball_sub hb)
    have h0 : p' = normalPoint p' (N p') 0 := by simp [normalPoint]
    have := T.uniq p' hp' _ hmem 0 _ (by simp [T.pos]) (lt_of_lt_of_le hh le_rfl)
      (h0.symm.trans heq)
    simp only [Function.comp_apply]
    rw [← this.1]
  have hev : (fun x => (N ∘ c.X) (c.G x).1) =ᶠ[𝓝[inSpace S] p] N := by
    filter_upwards [inter_mem_nhdsWithin (inSpace S) (hVo.mem_nhds hpV),
      self_mem_nhdsWithin] with p' hp' _
    exact (key p' hp').symm
  exact hcomp.continuousWithinAt.congr_of_eventuallyEq hev.symm (key p ⟨hp, hpV⟩)

end TubeData

end Cartan.NormalTube

namespace Cartan.NormalTube

open Cartan.Round

variable {n : ℕ}

attribute [local instance] fact_finrank_space

namespace TubeData

variable {S : Set (Cartan.Sphere (n + 1))} {N : Space (n + 2) → Space (n + 2)} {R : ℝ}
  (T : TubeData S N R)

/-- Moving the points of the tube along the normal geodesics by a fiber map. -/
def shift (S : Set (Cartan.Sphere (n + 1))) (N : Space (n + 2) → Space (n + 2)) (R : ℝ)
    (h : Space (n + 2) → ℝ) (F : ℝ → ℝ → ℝ) (q : Cartan.Sphere (n + 1)) : Space (n + 2) :=
  open Classical in
  if q ∈ tubeRegion S N R then
    normalPoint (foot S N R q) (N (foot S N R q)) (F (h (foot S N R q)) (height S N R q))
  else q.val

variable {h : Space (n + 2) → ℝ} {F G : ℝ → ℝ → ℝ} {r₀ : ℝ}

theorem shift_of_mem {q : Cartan.Sphere (n + 1)} (hq : q ∈ tubeRegion S N R) :
    shift S N R h F q =
      normalPoint (foot S N R q) (N (foot S N R q)) (F (h (foot S N R q)) (height S N R q)) := by
  simp [shift, hq]

theorem shift_of_not_mem {q : Cartan.Sphere (n + 1)} (hq : q ∉ tubeRegion S N R) :
    shift S N R h F q = q.val := by
  simp [shift, hq]

include T

theorem norm_shift (q : Cartan.Sphere (n + 1)) : ‖shift S N R h F q‖ = 1 := by
  by_cases hq : q ∈ tubeRegion S N R
  · rw [shift_of_mem hq]; exact T.norm_normalPoint (foot_mem hq).1 _
  · rw [shift_of_not_mem hq]; simp

theorem shift_mem (hh : ∀ p ∈ inSpace S, |h p| < r₀)
    (hFlt : ∀ c, |c| < r₀ → ∀ a, |a| < R → |F c a| < R) {q q' : Cartan.Sphere (n + 1)}
    (hq : q ∈ tubeRegion S N R) (hq' : q'.val = shift S N R h F q) :
    q' ∈ tubeRegion S N R ∧ foot S N R q' = foot S N R q ∧
      height S N R q' = F (h (foot S N R q)) (height S N R q) := by
  obtain ⟨hp, ha, _⟩ := foot_mem hq
  have hlt := hFlt _ (hh _ hp) _ ha
  rw [shift_of_mem hq] at hq'
  exact ⟨⟨_, hp, _, hlt, hq'⟩, T.foot_height le_rfl hp hlt hq'⟩

theorem shift_shift (hh : ∀ p ∈ inSpace S, |h p| < r₀)
    (hFlt : ∀ c, |c| < r₀ → ∀ a, |a| < R → |F c a| < R)
    (hFG : ∀ c, |c| < r₀ → ∀ a, |a| < R → G c (F c a) = a) {q q' : Cartan.Sphere (n + 1)}
    (hq' : q'.val = shift S N R h F q) : shift S N R h G q' = q.val := by
  by_cases hq : q ∈ tubeRegion S N R
  · obtain ⟨hmem, hfoot, hheight⟩ := T.shift_mem hh hFlt hq hq'
    obtain ⟨hp, ha, hqeq⟩ := foot_mem hq
    rw [shift_of_mem hmem, hfoot, hheight, hFG _ (hh _ hp) _ ha, hqeq]
  · rw [shift_of_not_mem hq] at hq'
    have : q' = q := Subtype.ext hq'
    subst this
    rw [shift_of_not_mem hq]

theorem contMDiff_shift (hsm : SmoothAlong n (inSpace S) h) (hh : ∀ p ∈ inSpace S, |h p| < r₀)
    (hFs : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) (Ioo (-r₀) r₀ ×ˢ (univ : Set ℝ)))
    (hFfar : ∀ c, |c| < r₀ → ∀ a, R / 2 ≤ |a| → F c a = a) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Space (n + 2)) ∞ (shift S N R h F) := by
  intro q
  set Tset := (fun z : Space (n + 2) × ℝ => normalPoint z.1 (N z.1) z.2) ''
    (inSpace S ×ˢ Icc (-(R / 2)) (R / 2))
  have hNc := T.continuousOn_normal
  have hTc : IsCompact Tset := by
    apply (T.compact.prod isCompact_Icc).image_of_continuousOn
    have h1 : ContinuousOn (fun z : Space (n + 2) × ℝ => N z.1) (inSpace S ×ˢ Icc (-(R / 2)) (R / 2)) :=
      hNc.comp continuousOn_fst (fun z hz => hz.1)
    unfold normalPoint
    exact ((Real.continuous_cos.comp continuous_snd).continuousOn.smul continuousOn_fst).add
      ((Real.continuous_sin.comp continuous_snd).continuousOn.smul h1)
  by_cases hqT : q.val ∈ Tset
  · obtain ⟨⟨p, a⟩, ⟨hp, ha⟩, hqa⟩ := hqT
    have ha' : |a| < R := by
      rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, T.pos]
    have hq : q ∈ tubeRegion S N R := ⟨p, hp, a, ha', hqa.symm⟩
    obtain ⟨c, V, hVo, hqV, hGV, hball, hV⟩ := T.local_rep T.pos le_rfl hq
    have hG : ContDiffAt ℝ ∞ c.G q.val := hGV.contDiffAt (hVo.mem_nhds hqV)
    have hU : (c.G q.val).1 ∈ c.U := c.ball_sub (hball _ hqV)
    have hfst : ContDiffAt ℝ ∞ (fun x => (c.G x).1) q.val := contDiffAt_fst.comp q.val hG
    have hsnd : ContDiffAt ℝ ∞ (fun x => (c.G x).2.1) q.val :=
      contDiffAt_fst.comp q.val (contDiffAt_snd.comp q.val hG)
    have hXc : ContDiffAt ℝ ∞ (fun x => c.X (c.G x).1) q.val :=
      (c.chart.contDiffAt_X hU).comp q.val hfst
    have hNX : ContDiffAt ℝ ∞ (fun x => N (c.X (c.G x).1)) q.val :=
      ContDiffAt.comp (g := N ∘ c.X) (f := fun x => (c.G x).1) q.val (c.chart.contDiffAt_N hU) hfst
    have hhX : ContDiffAt ℝ ∞ (fun x => h (c.X (c.G x).1)) q.val :=
      ContDiffAt.comp (g := h ∘ c.X) (f := fun x => (c.G x).1) q.val (c.chart.contDiffAt_comp hsm hU)
        hfst
    have hmemP : c.X (c.G q.val).1 ∈ inSpace S := c.chart.mem hU
    have hFat : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2)
        (h (c.X (c.G q.val).1), (c.G q.val).2.1) :=
      hFs.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨abs_lt.mp (hh _ hmemP), trivial⟩)
    have hFc : ContDiffAt ℝ ∞ (fun x => F (h (c.X (c.G x).1)) (c.G x).2.1) q.val :=
      ContDiffAt.comp (g := fun z : ℝ × ℝ => F z.1 z.2)
        (f := fun x => (h (c.X (c.G x).1), (c.G x).2.1)) q.val hFat (hhX.prodMk hsnd)
    refine contMDiffAt_of_local (contDiffAt_normalPoint hXc hNX hFc) ?_
    filter_upwards [(hVo.preimage continuous_subtype_val).mem_nhds hqV] with q' hq'
    obtain ⟨hreg, hfoot, hheight⟩ := hV q' hq'
    rw [shift_of_mem hreg, hfoot, hheight]
  · have hopen : IsOpen (Subtype.val ⁻¹' Tsetᶜ : Set (Cartan.Sphere (n + 1))) :=
      hTc.isClosed.isOpen_compl.preimage continuous_subtype_val
    refine contMDiffAt_of_local (F := id) contDiffAt_id ?_
    filter_upwards [hopen.mem_nhds hqT] with q' hq'
    by_cases hreg : q' ∈ tubeRegion S N R
    · obtain ⟨hp, ha, hqeq⟩ := foot_mem hreg
      rw [shift_of_mem hreg]
      have hfar : R / 2 ≤ |height S N R q'| := by
        by_contra hlt
        push Not at hlt
        apply hq'
        refine ⟨(foot S N R q', height S N R q'), ⟨hp, ?_⟩, hqeq.symm⟩
        exact ⟨by linarith [neg_abs_le (height S N R q')], by linarith [le_abs_self (height S N R q')]⟩
      rw [hFfar _ (hh _ hp) _ hfar, ← hqeq]
      rfl
    · rw [shift_of_not_mem hreg]; rfl

theorem ambientGraph : ∃ r₀ > 0, r₀ ≤ R ∧ AmbientGraph S N r₀ := by
  obtain ⟨χ, hχ, hχ0, hχR, hχ01, M, hM, hMb⟩ := exists_cutoff T.pos
  have hr₀ : 0 < fiberRadius R M := fiberRadius_pos T.pos hM
  have hr₀R4 : fiberRadius R M ≤ R / 4 := min_le_left _ _
  refine ⟨fiberRadius R M, hr₀, by linarith [T.pos], ?_⟩
  intro h hsm hh
  set r₀ := fiberRadius R M
  have hFlt1 : ∀ c, |c| < r₀ → ∀ a, |a| < R → |fiberMap χ c a| < R :=
    fun c hc a ha => abs_fiberMap_lt hχR hχ01 (lt_of_lt_of_le hc hr₀R4) ha
  have hFlt2 : ∀ c, |c| < r₀ → ∀ a, |a| < R → |fiberInv χ c a| < R :=
    fun c hc a ha => abs_fiberInv_lt hχ hχR hχ01 hM hMb T.pos hc ha
  have hFfar1 : ∀ c, |c| < r₀ → ∀ a, R / 2 ≤ |a| → fiberMap χ c a = a :=
    fun c _ a ha => fiberMap_far hχR c a ha
  have hFfar2 : ∀ c, |c| < r₀ → ∀ a, R / 2 ≤ |a| → fiberInv χ c a = a :=
    fun c hc a ha => fiberInv_far hχ hχR hM hMb T.pos hc a ha
  have hFs1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => fiberMap χ z.1 z.2) (Ioo (-r₀) r₀ ×ˢ (univ : Set ℝ)) :=
    (contDiff_fiberMap hχ).contDiffOn
  have hFs2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => fiberInv χ z.1 z.2) (Ioo (-r₀) r₀ ×ˢ (univ : Set ℝ)) :=
    contDiffOn_fiberInv hχ hχR hM hMb T.pos
  have hinv12 : ∀ c, |c| < r₀ → ∀ a, |a| < R → fiberInv χ c (fiberMap χ c a) = a :=
    fun c hc a _ => fiberInv_fiberMap hχ hM hMb hc a
  have hinv21 : ∀ c, |c| < r₀ → ∀ a, |a| < R → fiberMap χ c (fiberInv χ c a) = a :=
    fun c _ a _ => fiberMap_fiberInv hχ hχR T.pos c a
  have hsph1 : ∀ q, shift S N R h (fiberMap χ) q ∈ Metric.sphere (0 : Space (n + 2)) 1 :=
    fun q => mem_sphere_zero_iff_norm.mpr (T.norm_shift q)
  have hsph2 : ∀ q, shift S N R h (fiberInv χ) q ∈ Metric.sphere (0 : Space (n + 2)) 1 :=
    fun q => mem_sphere_zero_iff_norm.mpr (T.norm_shift q)
  let f : Cartan.Sphere (n + 1) → Cartan.Sphere (n + 1) :=
    Set.codRestrict (shift S N R h (fiberMap χ)) _ hsph1
  let g : Cartan.Sphere (n + 1) → Cartan.Sphere (n + 1) :=
    Set.codRestrict (shift S N R h (fiberInv χ)) _ hsph2
  have hgf : ∀ q, g (f q) = q := fun q =>
    Subtype.ext (T.shift_shift hh hFlt1 hinv12 (q' := f q) rfl)
  have hfg : ∀ q, f (g q) = q := fun q =>
    Subtype.ext (T.shift_shift hh hFlt2 hinv21 (q' := g q) rfl)
  let Φ : Diffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) (Cartan.Sphere (n + 1)) (Cartan.Sphere (n + 1)) ∞ :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      contMDiff_toFun := (T.contMDiff_shift hsm hh hFs1 hFfar1).codRestrict_sphere hsph1
      contMDiff_invFun := (T.contMDiff_shift hsm hh hFs2 hFfar2).codRestrict_sphere hsph2 }
  have hval : ∀ p ∈ S, (Φ p).val = normalPoint p.val (N p.val) (h p.val) := by
    intro p hp
    have hpP : p.val ∈ inSpace S := ⟨p, hp, rfl⟩
    have h0 : p.val = normalPoint p.val (N p.val) 0 := by simp [normalPoint]
    have hreg : p ∈ tubeRegion S N R := ⟨p.val, hpP, 0, by simp [T.pos], h0⟩
    obtain ⟨hfoot, hheight⟩ := T.foot_height le_rfl hpP (by simp [T.pos]) h0
    show shift S N R h (fiberMap χ) p = _
    rw [shift_of_mem hreg, hfoot, hheight, fiberMap_zero hχ0]
  refine ⟨Φ, hval, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.val, ⟨p, hp, rfl⟩, (hval p hp).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
    exact ⟨p, hp, Subtype.ext ((hval p hp).trans hq)⟩

end TubeData

end Cartan.NormalTube
