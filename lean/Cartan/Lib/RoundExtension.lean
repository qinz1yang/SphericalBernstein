import Cartan.Lib.RoundChartGeometry

/-!
Ambient extensions of fields that are smooth along a compact regular surface: a local
left inverse of a chart (inverse function theorem) and a finite smooth partition of unity
near the surface. The partition lemma is adapted from code by Zhengyang Zhang (Apache-2.0),
upgraded to smooth cutoffs.
-/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.RoundVar

open Cartan.Round

variable {n N : ℕ}

theorem exists_local_leftInverse_contDiff {X : Space n → Space N} {b : Space n} {k : ℕ}
    (hX : ContDiffAt ℝ k X b) (hk : 1 ≤ k) (hinj : Function.Injective (fderiv ℝ X b)) :
    ∃ π : Space N → Space n, ContDiffAt ℝ k π (X b) ∧ π (X b) = b ∧
      ∀ᶠ x in 𝓝 b, π (X x) = x := by
  obtain ⟨L₀, hL₀⟩ := (fderiv ℝ X b).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let L : Space N →L[ℝ] Space n := LinearMap.toContinuousLinearMap L₀
  have hLA : L.comp (fderiv ℝ X b) = ContinuousLinearMap.id ℝ (Space n) := by
    ext1 v
    exact LinearMap.congr_fun hL₀ v
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have hXd : DifferentiableAt ℝ X b := hX.differentiableAt hk0
  have hD : HasFDerivAt (fun x => L (X x))
      ((ContinuousLinearEquiv.refl ℝ (Space n) : Space n ≃L[ℝ] Space n) : Space n →L[ℝ] Space n) b := by
    have := L.hasFDerivAt.comp b hXd.hasFDerivAt
    rw [hLA] at this
    exact this
  have hC : ContDiffAt ℝ k (fun x => L (X x)) b := L.contDiff.contDiffAt.comp b hX
  refine ⟨fun y => hC.localInverse hD hk0 (L y), ?_, ?_, ?_⟩
  · exact (hC.to_localInverse hD hk0).comp (X b) L.contDiff.contDiffAt
  · exact hC.localInverse_apply_image hD hk0
  · exact (hC.hasStrictFDerivAt' hD hk0).eventually_left_inverse

theorem exists_local_extension {S : Set (Space N)} {X : Space n → Space N} {D : Set (Space n)}
    (hpar : ParametrizesOn S X D) {b : Space n} (hb : b ∈ D) {k : ℕ} (hk : 1 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space N → E}
    (hf : ContDiffAt ℝ k (f ∘ X) b) :
    ∃ U : Set (Space N), IsOpen U ∧ X b ∈ U ∧ ∃ g : Space N → E, ContDiffOn ℝ k g U ∧
      ∀ y ∈ S ∩ U, g y = f y := by
  obtain ⟨hD, hsmooth, hinj, hemb, W, hW, himage⟩ := hpar
  have hXk : ContDiffAt ℝ k X b :=
    (hsmooth.contDiffAt (hD.mem_nhds hb)).of_le (by exact_mod_cast le_top)
  obtain ⟨π, hπ, hπb, hleft⟩ := exists_local_leftInverse_contDiff hXk hk (hinj b hb)
  set g : Space N → E := fun y => f (X (π y))
  have hg : ContDiffAt ℝ k g (X b) := by
    have hf' : ContDiffAt ℝ k (f ∘ X) (π (X b)) := by rw [hπb]; exact hf
    exact hf'.comp (X b) hπ
  obtain ⟨U1, hU1g, hU1o, hU1b⟩ := _root_.eventually_nhds_iff.1 (hg.eventually (by simp))
  obtain ⟨B, hBleft, hBo, hbB⟩ := _root_.eventually_nhds_iff.1 hleft
  have hopenD : IsOpen {x : D | x.val ∈ B} := hBo.preimage continuous_subtype_val
  obtain ⟨O, hOo, hO⟩ := hemb.isInducing.isOpen_iff.1 hopenD
  have hXbW : X b ∈ S ∩ W := by rw [← himage]; exact mem_image_of_mem _ hb
  have hXbO : X b ∈ O := by
    have : (⟨b, hb⟩ : D) ∈ (fun x : D => X x) ⁻¹' O := by rw [hO]; exact hbB
    exact this
  refine ⟨U1 ∩ O ∩ W, (hU1o.inter hOo).inter hW, ⟨⟨hU1b, hXbO⟩, hXbW.2⟩, g, ?_, ?_⟩
  · intro y hy
    exact (hU1g y hy.1.1).contDiffWithinAt
  · rintro y ⟨hyS, ⟨-, hyO⟩, hyW⟩
    have : y ∈ X '' D := by rw [himage]; exact ⟨hyS, hyW⟩
    obtain ⟨x, hx, rfl⟩ := this
    have hxB : x ∈ B := by
      have : (⟨x, hx⟩ : D) ∈ (fun x : D => X x) ⁻¹' O := hyO
      rw [hO] at this
      exact this
    simp only [g, hBleft x hxB]

/-- Smooth finite partition of unity near a compact set, subordinate to a local property. -/
theorem exists_finite_smooth_partition_near_compact (C : Set (Space N)) (P : Set (Space N) → Prop)
    (hC : IsCompact C) (hP : ∀ y ∈ C, ∃ U : Set (Space N), IsOpen U ∧ y ∈ U ∧ P U) :
    ∃ (p : ℕ) (ζ : Fin p → Space N → ℝ) (O : Set (Space N)), IsOpen O ∧ C ⊆ O ∧
      (∀ z ∈ O, ∑ q, ζ q z = 1) ∧ ∀ q, ContDiff ℝ ∞ (ζ q) ∧ HasCompactSupport (ζ q) ∧
        ∃ U : Set (Space N), P U ∧ tsupport (ζ q) ⊆ U := by
  have hrad : ∀ y ∈ C, ∃ ε > 0, ∃ U : Set (Space N), P U ∧ ball y ε ⊆ U := fun y hy ↦ by
    obtain ⟨U, hUo, hyU, hPU⟩ := hP y hy
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo y hyU
    exact ⟨ε, hε, U, hPU, hεU⟩
  choose! ε hε U hPU hεU using hrad
  obtain ⟨p, c, hcC, hCc⟩ : ∃ (p : ℕ) (c : Fin p → Space N), (∀ q, c q ∈ C) ∧
      C ⊆ ⋃ q, ball (c q) (ε (c q) / 4) := by
    obtain ⟨T, hTC, hCT⟩ := hC.elim_nhds_subcover (fun y ↦ ball y (ε y / 4))
      fun y hy ↦ ball_mem_nhds y (by linarith [hε y hy])
    refine ⟨T.card, fun q ↦ T.equivFin.symm q, fun q ↦ hTC _ (T.equivFin.symm q).2, fun z hz ↦ ?_⟩
    obtain ⟨y, hyT, hzy⟩ := mem_iUnion₂.1 (hCT hz)
    exact mem_iUnion.2 ⟨T.equivFin ⟨y, hyT⟩, by simpa using hzy⟩
  have hεc : ∀ q, 0 < ε (c q) := fun q ↦ hε _ (hcC q)
  let β : ∀ q, ContDiffBump (c q) := fun q ↦
    ⟨ε (c q) / 4, ε (c q) / 2, by linarith [hεc q], by linarith [hεc q]⟩
  refine ⟨p, fun q x ↦ β q x * ∏ l ∈ Finset.univ with l < q, (1 - β l x),
    ⋃ q, ball (c q) (ε (c q) / 4), isOpen_iUnion fun q ↦ isOpen_ball, hCc, fun z hz ↦ ?_,
    fun q ↦ ⟨?_, ?_, U (c q), hPU _ (hcC q), ?_⟩⟩
  · obtain ⟨q₀, hzq₀⟩ := mem_iUnion.1 hz
    have h1 : β q₀ z = 1 := (β q₀).one_of_mem_closedBall (ball_subset_closedBall hzq₀)
    have h0 : ∏ q, (1 - β q z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q₀) (sub_eq_zero.2 h1.symm)
    have key := Finset.prod_one_sub_ordered Finset.univ fun q ↦ β q z
    rw [h0, eq_comm, sub_eq_zero] at key
    exact key.symm
  · exact (β q).contDiff.mul (contDiff_prod fun l _ ↦ contDiff_const.sub (β l).contDiff)
  · exact (β q).hasCompactSupport.mul_right
  · calc tsupport (fun x ↦ β q x * ∏ l ∈ Finset.univ with l < q, (1 - β l x))
        ⊆ tsupport (β q) := tsupport_mul_subset_left
      _ = closedBall (c q) (ε (c q) / 2) := (β q).tsupport_eq
      _ ⊆ ball (c q) (ε (c q)) := closedBall_subset_ball (by linarith [hεc q])
      _ ⊆ U (c q) := hεU _ (hcC q)

theorem exists_global_extension {S : Set (Space N)} (hS : IsCompact S) (hreg : Regular n S)
    {k : ℕ} (hk : 1 ≤ k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space N → E} (hf : SmoothAlong n S f) :
    ∃ g : Space N → E, ContDiff ℝ k g ∧ HasCompactSupport g ∧ ∀ y ∈ S, g y = f y := by
  let P : Set (Space N) → Prop := fun U => IsOpen U ∧ ∃ g : Space N → E, ContDiffOn ℝ k g U ∧
    ∀ y ∈ S ∩ U, g y = f y
  have hP : ∀ y ∈ S, ∃ U : Set (Space N), IsOpen U ∧ y ∈ U ∧ P U := by
    intro y hy
    obtain ⟨patch, hpt, D, hbD, hpar⟩ := hreg y hy
    have hfX : ContDiffAt ℝ k (f ∘ patch.chart) patch.base :=
      (hf y patch ⟨hpt, D, hbD, hpar⟩).of_le (by exact_mod_cast le_top)
    obtain ⟨U, hUo, hyU, g, hg, hgf⟩ := exists_local_extension hpar hbD hk hfX
    rw [hpt] at hyU
    exact ⟨U, hUo, hyU, hUo, g, hg, hgf⟩
  obtain ⟨p, ζ, O, hOo, hSO, hsum, hζ⟩ := exists_finite_smooth_partition_near_compact S P hS hP
  choose hζs hζc U hPU hζU using hζ
  choose hUo g hg hgf using hPU
  refine ⟨fun y => ∑ q, ζ q y • g q y, ?_, ?_, ?_⟩
  · apply ContDiff.sum
    intro q _
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U q
    · exact ((hζs q).contDiffAt.of_le (by exact_mod_cast le_top)).smul
        ((hg q).contDiffAt ((hUo q).mem_nhds hx))
    · have hxt : x ∉ tsupport (ζ q) := fun h => hx (hζU q h)
      rw [notMem_tsupport_iff_eventuallyEq] at hxt
      exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (by filter_upwards [hxt] with z hz; simp [hz])
  · apply HasCompactSupport.intro (K := ⋃ q, tsupport (ζ q))
    · exact isCompact_iUnion fun q => hζc q
    · intro x hx
      apply Finset.sum_eq_zero
      intro q _
      have : x ∉ tsupport (ζ q) := fun h => hx (mem_iUnion.2 ⟨q, h⟩)
      rw [image_eq_zero_of_notMem_tsupport this, zero_smul]
  · intro y hy
    have h1 : ∀ q, ζ q y • g q y = ζ q y • f y := by
      intro q
      by_cases h : ζ q y = 0
      · simp [h]
      · have : y ∈ U q := hζU q (subset_tsupport _ h)
        rw [hgf q y ⟨hy, this⟩]
    simp_rw [h1]
    rw [← Finset.sum_smul, hsum y (hSO hy), one_smul]

end Cartan.RoundVar
