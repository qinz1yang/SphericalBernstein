import Mathlib

noncomputable section

universe u v w
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Cartan.Polar
private theorem hasFDerivAt_integral_compactOn_aux
    {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U)
    (F : V → X → W) (F' : V → X → (V →L[ℝ] W))
    (hF : ContinuousOn (fun p : V × X => F p.1 p.2) (U ×ˢ (Set.univ : Set X)))
    (hF' : ContinuousOn (fun p : V × X => F' p.1 p.2) (U ×ˢ (Set.univ : Set X)))
    (hdiff : ∀ u : V, u ∈ U → ∀ x : X,
      HasFDerivAt (fun v : V => F v x) (F' u x) u)
    (u : V) (hu : u ∈ U) :
    HasFDerivAt (fun v : V => ∫ x, F v x ∂μ) (∫ x, F' u x ∂μ) u := by
  have hslice (v : V) (hv : v ∈ U) : Continuous (F v) := by
    rw [← continuousOn_univ]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨hv, mem_univ x⟩)
  have hslice' : Continuous (F' u) := by
    rw [← continuousOn_univ]
    exact hF'.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨hu, mem_univ x⟩)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_bound_of_continuousOn
    hslice'.continuousOn
  let A := (U ×ˢ (univ : Set X)) ∩
    (fun p : V × X => ‖F' p.1 p.2‖) ⁻¹' Iio (C + 1)
  have hA : IsOpen A :=
    hF'.norm.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Iio
  have hsub : ({u} : Set V) ×ˢ (univ : Set X) ⊆ A := by
    rintro ⟨v, x⟩ ⟨rfl, hx⟩
    exact ⟨⟨hu, hx⟩, (hC x hx).trans_lt (lt_add_one C)⟩
  obtain ⟨S, T, hS, _, huS, hT, hST⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hA hsub
  have hnear : S ∩ U ∈ 𝓝 u :=
    (hS.inter hU).mem_nhds ⟨singleton_subset_iff.mp huS, hu⟩
  have hmeas : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (F v) μ := by
    filter_upwards [hnear] with v hv
    exact (hslice v hv.2).aestronglyMeasurable
  have hint : Integrable (F u) μ :=
    integrableOn_univ.mp ((hslice u hu).continuousOn.integrableOn_compact isCompact_univ)
  have hbound : ∀ᵐ x ∂μ, ∀ v ∈ S ∩ U, ‖F' v x‖ ≤ C + 1 := by
    filter_upwards [] with x
    intro v hv
    exact le_of_lt (hST (show (v, x) ∈ S ×ˢ T from ⟨hv.1, hT (mem_univ x)⟩)).2
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hnear hmeas hint
    hslice'.aestronglyMeasurable hbound (integrable_const (C + 1))
    (Filter.Eventually.of_forall fun x v hv => hdiff v hv.2 x)

private theorem contDiffOn_integral_subtype_of_isCompact_nat_aux
    {V : Type u} {X : Type w} {F : Type (max u v)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {K : Set X} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {U : Set V} {Ω : Set (V × X)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ×ˢ K ⊆ Ω)
    {f : V × X → F} (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun v => ∫ s : K, f (v, s) ∂μ) U := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    apply continuousOn_integral_of_compact_support (μ := μ)
      (isCompact_univ : IsCompact (univ : Set K))
    · exact hf.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
    · intro _ s _ hs
      exact (hs (mem_univ s)).elim
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    let D : V × X → V →L[ℝ] F := fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ V X)
    have hD : ContDiffOn ℝ n D Ω :=
      (hf.fderiv_of_isOpen hΩ le_rfl).clm_comp contDiffOn_const
    have hd (v : V) (hv : v ∈ U) :
        HasFDerivAt (fun v => ∫ s : K, f (v, s) ∂μ)
          (∫ s : K, D (v, s) ∂μ) v := by
      apply hasFDerivAt_integral_compactOn_aux μ hU
        (fun v (s : K) => f (v, s))
        (fun v (s : K) => D (v, s))
      · exact hf.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
      · exact hD.continuousOn.comp (by fun_prop) (fun p hp => hsub ⟨hp.1, p.2.property⟩)
      · intro w hw s
        have hdf := (hf.one_of_succ.differentiableOn one_ne_zero _
          (hsub (show (w, (s : X)) ∈ U ×ˢ K from ⟨hw, s.property⟩))).differentiableAt
          (hΩ.mem_nhds (hsub (show (w, (s : X)) ∈ U ×ˢ K from ⟨hw, s.property⟩)))
        exact hdf.hasFDerivAt.comp w
          ((hasFDerivAt_id w).prodMk (hasFDerivAt_const (s : X) w))
      · exact hv
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun v hv => (hd v hv).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (F := V →L[ℝ] F) hD).congr (fun v hv => (hd v hv).fderiv)

private theorem contDiffOn_integral_subtype_of_isCompact_aux
    {V : Type u} {X : Type w} {F : Type (max u v)}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) {K : Set X} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {U : Set V} {Ω : Set (V × X)}
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hsub : U ×ˢ K ⊆ Ω) {f : V × X → F}
    (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun v => ∫ s : K, f (v, s) ∂μ) U := by
  suffices hnat : ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOn ℝ m
      (fun v => ∫ s : K, f (v, s) ∂μ) U by
    cases n using ENat.recTopCoe with
    | top => exact contDiffOn_infty.mpr (fun m => hnat m le_top)
    | coe m => exact hnat m le_rfl
  intro m hm
  let L : ULift.{0} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hlift : ContDiffOn ℝ m (fun z => L.symm (f z)) Ω :=
    L.symm.contDiff.comp_contDiffOn (hf.of_le (by exact_mod_cast hm))
  have hi := contDiffOn_integral_subtype_of_isCompact_nat_aux m hK μ hU hΩ hsub hlift
  have h := L.contDiff.comp_contDiffOn hi
  apply h.congr
  intro x _
  simp only [Function.comp_apply, ← L.integral_comp_comm, L.apply_symm_apply]

theorem contDiffOn_integral_of_isCompact
    {V : Type u} {X : Type w} {F : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ∞) {K : Set X} (hK : IsCompact K)
    (μ : Measure X) [IsFiniteMeasure (μ.restrict K)]
    {U : Set V} {Ω : Set (V × X)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hsub : U ×ˢ K ⊆ Ω)
    {f : V × X → F} (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun v => ∫ s in K, f (v, s) ∂μ) U := by
  let μK : Measure K := Measure.comap (Subtype.val : K → X) μ
  have hval : MeasurableEmbedding (Subtype.val : K → X) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have hμK : μK = Measure.comap (Subtype.val : K → X) (μ.restrict K) := by
    ext s hs
    dsimp only [μK]
    rw [Measure.comap_apply _ Subtype.coe_injective (fun s hs => hval.measurableSet_image.2 hs) μ hs,
      Measure.comap_apply _ Subtype.coe_injective (fun s hs => hval.measurableSet_image.2 hs) (μ.restrict K) hs,
      Measure.restrict_apply' hK.measurableSet,
      Set.inter_eq_left.mpr (by rintro _ ⟨a, _, rfl⟩; exact a.property)]
  have : IsFiniteMeasure μK := by
    rw [hμK]
    infer_instance
  let L : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hfL : ContDiffOn ℝ n (fun z : V × X => L.symm (f z)) Ω :=
    L.symm.contDiff.comp_contDiffOn hf
  have h := contDiffOn_integral_subtype_of_isCompact_aux (F := ULift.{u} F) n hK μK hU hΩ hsub hfL
  have h' := L.contDiff.comp_contDiffOn h
  refine h'.congr ?_
  intro v _
  simp only [Function.comp_apply, ← L.integral_comp_comm, L.apply_symm_apply]
  exact (integral_subtype_comap hK.measurableSet (fun x : X => f (v, x))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_divide_linear_wall (wall : E →L[ℝ] ℝ) (normal : E) (hn : wall normal = 1)
    {field : E → ℝ} (hf : ContDiff ℝ ∞ field) (hz : ∀ point, wall point = 0 → field point = 0) :
    ∃ quotient : E → ℝ, ContDiff ℝ ∞ quotient ∧ ∀ point, field point = wall point * quotient point := by
  let path := fun point : E => fun time : ℝ => point + ((time - 1) * wall point) • normal
  let integrand := fun pair : E × ℝ => fderiv ℝ field (path pair.1 pair.2) normal
  have hpath : ContDiff ℝ ∞ (fun pair : E × ℝ => path pair.1 pair.2) := by
    dsimp [path]; fun_prop
  have hi : ContDiff ℝ ∞ integrand :=
    ((contDiff_infty_iff_fderiv.mp hf).2.comp hpath).clm_apply contDiff_const
  refine ⟨fun point => ∫ time in Icc (0 : ℝ) 1, integrand (point, time), ?_, ?_⟩
  · rw [← contDiffOn_univ]
    exact contDiffOn_integral_of_isCompact (⊤ : ℕ∞) isCompact_Icc volume isOpen_univ isOpen_univ
      (Set.subset_univ _) hi.contDiffOn
  · intro point
    have hline (time : ℝ) : HasDerivAt (path point) (wall point • normal) time := by
      simpa [path] using (((hasDerivAt_id time).sub_const 1).mul_const (wall point)).smul_const normal
        |>.const_add point
    have hd (time : ℝ) : HasDerivAt (fun time => field (path point time))
        (wall point * integrand (point, time)) time := by
      simpa [integrand, Function.comp_def] using! (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt time (hline time))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun time _ => hd time) ((continuous_const.mul (hi.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_const_mul] at h
    have hzero : field (path point 0) = 0 := hz _ (by simp [path, hn])
    rw [hzero, sub_zero] at h
    simpa [path] using h.symm

end Cartan.Polar
