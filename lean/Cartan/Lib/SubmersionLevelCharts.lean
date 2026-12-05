import Cartan.Lib.RoundPatchCalculus

/-!
Regular level sets of smooth submersions are `Regular`: the implicit function theorem
produces patches in the sense of `Cartan.Round.ParametrizesOn`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Round

theorem regular_of_submersion {n d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hdim : d + Module.finrank ℝ F = n)
    (S U : Set (Space n)) (hU : IsOpen U) (Φ : Space n → F) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hS : ∀ z ∈ S, z ∈ U ∧ Φ z = 0 ∧ LinearMap.range (fderiv ℝ Φ z : Space n →ₗ[ℝ] F) = ⊤)
    (hS' : ∀ z ∈ U, Φ z = 0 → z ∈ S) : Regular d S := by
  intro a ha
  obtain ⟨haU, hΦa, hsurj⟩ := hS a ha
  have hcd : ContDiffAt ℝ ∞ Φ a := hΦ.contDiffAt (hU.mem_nhds haU)
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ a) a := hcd.hasStrictFDerivAt (by simp)
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set f' := fderiv ℝ Φ a with hf'
  set K := LinearMap.ker (f' : Space n →ₗ[ℝ] F) with hK
  set φ := hstrict.implicitToOpenPartialHomeomorph Φ f' hsurj with hφ_def
  obtain ⟨P, hP⟩ : ∃ P : Space n →L[ℝ] K, ∀ x, φ x = (Φ x, P (x - a)) := ⟨_, fun x => rfl⟩
  have hPk : ∀ k : K, P k = k := by
    intro k
    have h1 := hstrict.implicitToOpenPartialHomeomorph_apply_ker hsurj k
    rw [hP] at h1
    simpa using (Prod.ext_iff.1 h1).2
  have hφfun : (φ : Space n → F × K) = fun x => (Φ x, P (x - a)) := funext hP
  have haS : a ∈ φ.source := hstrict.mem_implicitToOpenPartialHomeomorph_source hsurj
  -- dimension of the kernel
  have hrank := LinearMap.finrank_range_add_finrank_ker (f' : Space n →ₗ[ℝ] F)
  rw [hsurj, finrank_top, finrank_euclideanSpace_fin] at hrank
  have hKdim : Module.finrank ℝ (Space d) = Module.finrank ℝ K := by
    rw [finrank_euclideanSpace_fin, hK]; omega
  let e : Space d ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq hKdim
  -- invertible derivatives
  set O := range ((↑) : (Space n ≃L[ℝ] (F × K)) → Space n →L[ℝ] (F × K)) with hO
  have hOopen : IsOpen O := ContinuousLinearEquiv.isOpen
  have hcontD : ContinuousOn (fun x => (fderiv ℝ Φ x).prod P) U := by
    have h1 : ContinuousOn (fun x => fderiv ℝ Φ x) U := hΦ.continuousOn_fderiv_of_isOpen hU (by simp)
    have h2 : (fun x => (fderiv ℝ Φ x).prod P) =
        (fun x => ContinuousLinearMap.prodₗᵢ ℝ (fderiv ℝ Φ x, P)) := by
      funext x; rfl
    rw [h2]
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn (h1.prodMk continuousOn_const)
  set W := φ.source ∩ (U ∩ (fun x => (fderiv ℝ Φ x).prod P) ⁻¹' O) with hW
  have hWopen : IsOpen W := φ.open_source.inter (hcontD.isOpen_inter_preimage hU hOopen)
  have hfa : (f'.prod P) ∈ O := by
    have hinj : Function.Injective (f'.prod P : Space n →ₗ[ℝ] F × K) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h1 : f' v = 0 := congrArg Prod.fst hv
      have h2 : P v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ K := h1
      have := hPk ⟨v, hvK⟩
      rw [h2] at this
      exact (congrArg Subtype.val this).symm
    have hd2 : Module.finrank ℝ (Space n) = Module.finrank ℝ (F × K) := by
      rw [Module.finrank_prod, ← hKdim, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      omega
    refine ⟨(LinearMap.linearEquivOfInjective _ hinj hd2).toContinuousLinearEquiv, ?_⟩
    ext v <;> rfl
  have haW : a ∈ W := ⟨haS, haU, hfa⟩
  have hderiv : ∀ x ∈ W, ∃ ex : Space n ≃L[ℝ] (F × K), HasFDerivAt φ (ex : Space n →L[ℝ] F × K) x ∧
      ContDiffAt ℝ ∞ φ x := by
    intro x hx
    obtain ⟨_, hxU, ex, hex⟩ := hx
    have hcx : ContDiffAt ℝ ∞ Φ x := hΦ.contDiffAt (hU.mem_nhds hxU)
    refine ⟨ex, ?_, ?_⟩
    · rw [hφfun, hex]
      have h1 := (hcx.differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Space n => P (y - a)) P x := by
        have h3 := P.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3
      exact h1.prodMk h2
    · rw [hφfun]
      exact hcx.prodMk ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)
  -- the chart
  let ι : Space d → F × K := fun z => ((0 : F), e z)
  have hιlin : ι = ⇑((ContinuousLinearMap.inr ℝ F K).comp (e : Space d →L[ℝ] K)) := by
    funext z; rfl
  let chart : Space d → Space n := fun z => φ.symm (ι z)
  let D : Set (Space d) := ι ⁻¹' (φ.target ∩ φ.symm ⁻¹' W)
  have hDopen : IsOpen D := by
    have h1 := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hWopen
    have hc : Continuous ι := by rw [hιlin]; exact ContinuousLinearMap.continuous _
    exact h1.preimage hc
  have hφa : φ a = ι 0 := by
    rw [hP]
    simp [ι, hΦa]
  have hchart0 : chart 0 = a := by
    show φ.symm (ι 0) = a
    rw [← hφa, φ.left_inv haS]
  have h0D : (0 : Space d) ∈ D := by
    show ι 0 ∈ φ.target ∩ φ.symm ⁻¹' W
    rw [← hφa]
    exact ⟨φ.map_source haS, by simpa [φ.left_inv haS] using haW⟩
  have hchartD : ∀ z ∈ D, ∃ ex : Space n ≃L[ℝ] (F × K),
      HasFDerivAt chart ((ex.symm : F × K →L[ℝ] Space n).comp
        ((ContinuousLinearMap.inr ℝ F K).comp (e : Space d →L[ℝ] K))) z ∧ ContDiffAt ℝ ∞ chart z := by
    intro z hz
    obtain ⟨hzT, hzW⟩ := hz
    obtain ⟨ex, hex, hcx⟩ := hderiv _ hzW
    refine ⟨ex, ?_, ?_⟩
    · have h1 := φ.hasFDerivAt_symm hzT hex
      have h2 : HasFDerivAt ι ((ContinuousLinearMap.inr ℝ F K).comp (e : Space d →L[ℝ] K)) z := by
        rw [hιlin]; exact ContinuousLinearMap.hasFDerivAt _
      exact h1.comp z h2
    · have h1 := φ.contDiffAt_symm hzT hex hcx
      have h2 : ContDiffAt ℝ ∞ ι z := by rw [hιlin]; exact ContinuousLinearMap.contDiff _ |>.contDiffAt
      exact h1.comp z h2
  have hcontchart : ContDiffOn ℝ ∞ chart D := fun z hz => by
    obtain ⟨_, _, h⟩ := hchartD z hz
    exact h.contDiffWithinAt
  refine ⟨⟨chart, 0⟩, hchart0, D, h0D, hDopen, hcontchart, ?_, ?_, W, hWopen, ?_⟩
  · intro z hz
    obtain ⟨ex, hex, _⟩ := hchartD z hz
    rw [hex.fderiv]
    intro u v huv
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at huv
    have h1 := ex.symm.injective huv
    have h2 : e u = e v := by simpa using congrArg Prod.snd h1
    exact e.injective h2
  · -- embedding
    let g : Space n → Space d := fun x => e.symm (P (x - a))
    have hg : Continuous g := by
      exact e.symm.continuous.comp (P.continuous.comp (continuous_id.sub continuous_const))
    have hgc : ∀ z ∈ D, g (chart z) = z := by
      intro z hz
      have h1 : φ (chart z) = ι z := φ.right_inv hz.1
      rw [hP] at h1
      have h2 := congrArg Prod.snd h1
      simp only [ι] at h2
      simp only [g, h2, ContinuousLinearEquiv.symm_apply_apply]
    have hcr : Continuous (fun z : D => chart z) := hcontchart.continuousOn.restrict
    refine ⟨?_, ?_⟩
    · apply Topology.IsInducing.of_comp hcr hg
      have : (g ∘ fun z : D => chart z) = Subtype.val := by
        funext z; exact hgc z z.2
      rw [this]
      exact Topology.IsInducing.subtypeVal
    · intro z w hzw
      apply Subtype.ext
      have := congrArg g hzw
      simp only at this
      rwa [hgc z z.2, hgc w w.2] at this
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzT, hzW⟩ := hz
      refine ⟨?_, hzW⟩
      have h1 : φ (chart z) = ι z := φ.right_inv hzT
      rw [hP] at h1
      have h2 := congrArg Prod.fst h1
      exact hS' _ hzW.2.1 h2
    · rintro ⟨hxS, hxW⟩
      have hΦx : Φ x = 0 := (hS x hxS).2.1
      refine ⟨e.symm (P (x - a)), ?_, ?_⟩
      · have hι : ι (e.symm (P (x - a))) = φ x := by
          rw [hP]; simp [ι, hΦx]
        show ι _ ∈ φ.target ∩ φ.symm ⁻¹' W
        rw [hι]
        exact ⟨φ.map_source hxW.1, by simpa [φ.left_inv hxW.1] using hxW⟩
      · have hι : ι (e.symm (P (x - a))) = φ x := by
          rw [hP]; simp [ι, hΦx]
        show φ.symm (ι _) = x
        rw [hι, φ.left_inv hxW.1]

end Cartan.Round
