import Mathlib
noncomputable section
open Set Filter Function Manifold Metric
open scoped Topology ContDiff Manifold
namespace Cartan.PhysicalHolderRetraction
section Inverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_smooth_localInverse {f : E → E} {s : Set E} {x : E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 4 f s) (hx : x ∈ s)
    (A : E ≃L[ℝ] E) (hA : HasFDerivAt f (A : E →L[ℝ] E) x) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ e.source ⊆ s ∧
      (e : E → E) = f ∧ ContDiffOn ℝ 4 e.symm e.target := by
  have hfx : ContDiffAt ℝ 4 f x := (hf x hx).contDiffAt (hs.mem_nhds hx)
  have hdf : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hs (by simp) x hx).continuousAt (hs.mem_nhds hx)
  have hinv : ∀ᶠ y in 𝓝 x, ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = fderiv ℝ f y := by
    have hAn : {D : E →L[ℝ] E | ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = D} ∈
        𝓝 (fderiv ℝ f x) := by
      rw [hA.fderiv]
      exact A.nhds
    exact hdf hAn
  obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem (hs.mem_nhds hx) hinv)
  let φ := hfx.toOpenPartialHomeomorph f hA (by simp : (4 : ℕ∞ω) ≠ 0)
  let e := φ.restrOpen V hVo
  have hxe : x ∈ e.source := ⟨hfx.mem_toOpenPartialHomeomorph_source hA (by simp), hxV⟩
  have hes : e.source ⊆ s := fun _ hy => (hVsub hy.2).1
  refine ⟨e, hxe, hes, rfl, ?_⟩
  intro y hy
  have hys := e.map_target hy
  obtain ⟨B, hB⟩ := (hVsub hys.2).2
  have hfy : ContDiffAt ℝ 4 f (e.symm y) :=
    (hf _ (hes hys)).contDiffAt (hs.mem_nhds (hes hys))
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm hy (f₀' := B)
  · change HasFDerivAt f (B : E →L[ℝ] E) (e.symm y)
    rw [hB]
    exact (hfy.differentiableAt (by simp)).hasFDerivAt
  · exact hfy

theorem exists_smooth_local_leftInverse {f : E → F} {s : Set E} {x : E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 4 f s) (hx : x ∈ s)
    (hi : Injective (fderiv ℝ f x)) :
    ∃ (r : F → E) (U : Set F) (V : Set E), IsOpen U ∧ f x ∈ U ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ ContDiffOn ℝ 4 r U ∧
      (∀ y ∈ V, r (f y) = y) ∧ r (f x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℝ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let A : F →L[ℝ] E := L.toContinuousLinearMap
  let h : E → E := A ∘ f
  have hh : ContDiffOn ℝ 4 h s := A.contDiff.comp_contDiffOn hf
  have hhderiv : HasFDerivAt h (ContinuousLinearMap.id ℝ E) x := by
    have hd := A.hasFDerivAt.comp x
      (((hf x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    convert hd using 1
    apply ContinuousLinearMap.ext
    intro v
    exact (congrArg (fun B : E →ₗ[ℝ] E => B v) hL).symm
  obtain ⟨e, hxe, hes, he, hei⟩ := exists_smooth_localInverse hs hh hx
    (ContinuousLinearEquiv.refl ℝ E) hhderiv
  let r : F → E := e.symm ∘ A
  let U : Set F := A ⁻¹' e.target
  have hUf : f x ∈ U := by
    change h x ∈ e.target
    rw [← he]
    exact e.map_source hxe
  have hr : ContDiffOn ℝ 4 r U := hei.comp A.contDiff.contDiffOn (fun _ hy => hy)
  have hleft (y : E) (hy : y ∈ e.source) : r (f y) = y := by
    change e.symm (h y) = y
    rw [← he]
    exact e.left_inv hy
  exact ⟨r, U, e.source, e.open_target.preimage A.continuous, hUf,
    e.open_source, hxe, hes, hr, hleft, hleft x hxe⟩

end Inverse
section Embedded
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 4 M]

set_option backward.isDefEq.respectTransparency false in

theorem exists_manifold_local_leftInverse {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 4 e) (p : M)
    (hi : Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (r : F → M) (U : Set F) (V : Set M),
      IsOpen U ∧ e p ∈ U ∧ ContMDiffOn 𝓘(ℝ, F) I 4 r U ∧
      IsOpen V ∧ p ∈ V ∧ (∀ q ∈ V, r (e q) = q) := by
  let c := extChartAt I p
  let f : E → F := e ∘ c.symm
  have hc : ContDiffOn ℝ 4 f c.target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) p)).contDiffOn
  have hsrc : p ∈ c.source := by rw [extChartAt_source]; exact mem_chart_source H p
  have hcp : c p ∈ c.target := c.map_source hsrc
  have hce : c p = I ((chartAt H p) p) := by
    simp only [c, extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  have hfe : f (c p) = e p := by
    dsimp only [f, Function.comp_apply]
    rw [c.left_inv hsrc]
  have hd : fderiv ℝ f (c p) = mfderiv I 𝓘(ℝ, F) e p := by
    rw [(he.mdifferentiable (by simp) p).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, f, c, fderivWithin_univ,
      ModelWithCorners.range_eq_univ]
    rfl
  obtain ⟨r₀, U₀, V₀, hU₀, hpU₀, hV₀, hpV₀, hVs, hr₀, hleft, hbase⟩ :=
    exists_smooth_local_leftInverse
      (isOpen_extChartAt_target (I := I) p) hc hcp (hd ▸ hi)
  let U : Set F := U₀ ∩ r₀ ⁻¹' c.target
  let V : Set M := (chartAt H p).source ∩ (chartAt H p) ⁻¹' (I ⁻¹' V₀)
  let r : F → M := c.symm ∘ r₀
  have hpU : e p ∈ U := by
    rw [← hfe]
    refine ⟨hpU₀, ?_⟩
    change r₀ (f (c p)) ∈ c.target
    rw [hbase]
    exact hcp
  have hr : ContMDiffOn 𝓘(ℝ, F) I 4 r U :=
    (contMDiffOn_extChartAt_symm (I := I) p).comp
      (hr₀.contMDiffOn.mono inter_subset_left) (fun _ hy => hy.2)
  refine ⟨r, U, V, ?_, hpU, hr, ?_, ⟨mem_chart_source H p, ?_⟩, ?_⟩
  · exact hr₀.continuousOn.isOpen_inter_preimage hU₀ (isOpen_extChartAt_target (I := I) p)
  · exact (chartAt H p).isOpen_inter_preimage (I.continuous_toFun.isOpen_preimage V₀ hV₀)
  · change I ((chartAt H p) p) ∈ V₀
    rw [← hce]
    exact hpV₀
  · intro q hq
    simp only [V, Set.mem_inter_iff, Set.mem_preimage] at hq
    have hqs : q ∈ c.source := by rw [extChartAt_source]; exact hq.1
    have hqc : c q = I ((chartAt H p) q) := by
      simp only [c, extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
    have hqf : f (c q) = e q := by
      dsimp only [f, Function.comp_apply]
      rw [c.left_inv hqs]
    have hmem : c q ∈ V₀ := by
      rw [hqc]
      exact hq.2
    change c.symm (r₀ (e q)) = q
    rw [← hqf, hleft (c q) hmem, c.left_inv hqs]

theorem exists_local_retraction_of_embedding {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 4 e) (hemb : _root_.Topology.IsEmbedding e)
    (p : M) (hi : Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (r : F → M) (U : Set F), IsOpen U ∧ e p ∈ U ∧
      ContMDiffOn 𝓘(ℝ, F) I 4 r U ∧ ∀ q, e q ∈ U → r (e q) = q := by
  obtain ⟨r, U, V, hU, hpU, hr, hV, hpV, hleft⟩ :=
    exists_manifold_local_leftInverse he p hi
  obtain ⟨W, hW, hVW⟩ := hemb.isInducing.isOpen_iff.mp hV
  refine ⟨r, U ∩ W, hU.inter hW, ⟨hpU, ?_⟩, hr.mono inter_subset_left, ?_⟩
  · rw [← hVW] at hpV
    exact hpV
  · intro q hq
    apply hleft q
    rw [← hVW]
    exact hq.2

theorem exists_smooth_local_collapse {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 4 e) (hemb : _root_.Topology.IsEmbedding e)
    (p : M) (hi : Injective (mfderiv I 𝓘(ℝ, F) e p)) :
    ∃ (Φ : F → F) (V : Set F), ContDiff ℝ 4 Φ ∧
      (∀ q, Φ (e q) = e q) ∧ IsOpen V ∧ e p ∈ V ∧ MapsTo Φ V (range e) := by
  obtain ⟨r, U, hU, hpU, hr, hleft⟩ := exists_local_retraction_of_embedding he hemb p hi
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hpU)
  let χ : ContDiffBump (e p) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hsupp : tsupport χ ⊆ U := by rw [χ.tsupport_eq]; exact hδU
  let Φ : F → F := fun z => z + χ z • (e (r z) - z)
  have hΦ : ContDiff ℝ 4 Φ := by
    apply contDiff_id.add
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · have hrz := (hr z (hsupp hz)).contMDiffAt (hU.mem_nhds (hsupp hz))
      exact χ.contDiff.contDiffAt.smul
        ((he.contMDiffAt.comp z hrz).contDiffAt.sub contDiffAt_id)
    · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
  have hfix (q : M) : Φ (e q) = e q := by
    by_cases hq : e q ∈ U
    · simp only [Φ, hleft q hq, sub_self, smul_zero, add_zero]
    · have hχ : χ (e q) = 0 := by
        by_contra hn
        exact hq (hsupp (subset_closure hn))
      simp only [Φ, hχ, zero_smul, add_zero]
  refine ⟨Φ, Metric.ball (e p) (δ / 2), hΦ, hfix,
    isOpen_ball, mem_ball_self (half_pos hδ), ?_⟩
  intro z hz
  have hχ : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  refine ⟨r z, ?_⟩
  simp only [Φ, hχ, one_smul, add_sub_cancel]

end Embedded
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_smooth_neighborhood_retraction_near_compact {S K : Set F}
    (hK : IsCompact K) (hKS : K ⊆ S)
    {ι : Type*} (Φ : ι → F → F) (V : ι → Set F)
    (hΦ : ∀ i, ContDiff ℝ 4 (Φ i)) (hfix : ∀ i q, q ∈ S → Φ i q = q)
    (hV : ∀ i, IsOpen (V i)) (hmap : ∀ i, MapsTo (Φ i) (V i) S)
    (hcover : K ⊆ ⋃ i, V i) :
    ∃ (R : F → F) (U : Set F), ContDiff ℝ 4 R ∧ IsOpen U ∧ K ⊆ U ∧
      MapsTo R U S ∧ ∀ q ∈ S, R q = q := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcover
  let C (l : List ι) : F → F := l.foldr (fun i f => Φ i ∘ f) id
  have hC (l : List ι) : ContDiff ℝ 4 (C l) ∧ (∀ q ∈ S, C l q = q) ∧
      ∀ q ∈ S, (∃ i ∈ l, q ∈ V i) → ∀ᶠ z in 𝓝 q, C l z ∈ S := by
    induction l with
    | nil =>
      refine ⟨contDiff_id, fun _ _ => rfl, ?_⟩
      rintro q hq ⟨i, hi, _⟩
      simp at hi
    | cons a l ih =>
      refine ⟨(hΦ a).comp ih.1, ?_, ?_⟩
      · intro q hq
        change Φ a (C l q) = q
        rw [ih.2.1 q hq, hfix a q hq]
      · rintro q hq ⟨i, hi, hqi⟩
        rcases List.mem_cons.mp hi with hia | hi
        · subst i
          have hcollapse : ∀ᶠ z in 𝓝 q, Φ a z ∈ S := by
            filter_upwards [(hV a).mem_nhds hqi] with z hz
            exact hmap a hz
          have hc : Tendsto (C l) (𝓝 q) (𝓝 q) := by
            have hct := ih.1.continuous.continuousAt (x := q)
            change Tendsto (C l) (𝓝 q) (𝓝 (C l q)) at hct
            rwa [ih.2.1 q hq] at hct
          exact hc.eventually hcollapse
        · filter_upwards [ih.2.2 q hq ⟨i, hi, hqi⟩] with z hz
          change Φ a (C l z) ∈ S
          rw [hfix a (C l z) hz]
          exact hz
  let R := C t.toList
  let U := interior (R ⁻¹' S)
  refine ⟨R, U, (hC _).1, isOpen_interior, ?_, fun _ hy => (interior_subset (s := R ⁻¹' S)) hy,
    (hC _).2.1⟩
  intro q hq
  obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.mp (ht hq)
  exact mem_interior_iff_mem_nhds.mpr ((hC _).2.2 q (hKS hq)
    ⟨i, Finset.mem_toList.mpr hit, hqi⟩)
end Cartan.PhysicalHolderRetraction
