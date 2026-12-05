import Cartan.Lib.GaussianSectionDivergence

/-!
Two parametrizations of the same set through the same point differ near the base by a smooth
reparametrization; the mean curvature against a vector normal to the chart is invariant.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.GaussianSection

open Cartan.Round

variable {d a : ℕ}

/-- A smooth transition map between two parametrizations of the same set. -/
theorem exists_transition {S : Set (Space a)} {X1 X2 : Space d → Space a} {D1 D2 : Set (Space d)}
    (h1 : ParametrizesOn S X1 D1) (h2 : ParametrizesOn S X2 D2) {u1 u2 : Space d}
    (hu1 : u1 ∈ D1) (hu2 : u2 ∈ D2) (heq : X1 u1 = X2 u2) :
    ∃ φ : Space d → Space d, ContDiffAt ℝ ∞ φ u2 ∧ φ u2 = u1 ∧ ∀ᶠ v in 𝓝 u2, X2 v = X1 (φ v) := by
  obtain ⟨hD1, hc1, hinj1, hemb1, U1, hU1, himg1⟩ := h1
  obtain ⟨hD2, hc2, -, -, U2, -, himg2⟩ := h2
  have hX1 : ContDiffAt ℝ ∞ X1 u1 := hc1.contDiffAt (hD1.mem_nhds hu1)
  have hX2 : ContDiffAt ℝ ∞ X2 u2 := hc2.contDiffAt (hD2.mem_nhds hu2)
  set L := fderiv ℝ X1 u1
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr (hinj1 u1 hu1))
  set A : Space a →L[ℝ] Space d := LinearMap.toContinuousLinearMap g
  have hAL : A.comp L = ContinuousLinearMap.id ℝ (Space d) := by
    ext1 v
    have := congrArg (fun m => m v) hg
    simpa [A] using this
  set f : Space d → Space d := fun v => A (X1 v)
  have hf : ContDiffAt ℝ ∞ f u1 := A.contDiff.contDiffAt.comp u1 hX1
  have hf' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ (Space d) : Space d ≃L[ℝ] Space d) :
      Space d →L[ℝ] Space d) u1 := by
    have h : HasFDerivAt f (A.comp L) u1 :=
      A.hasFDerivAt.comp u1 (hX1.differentiableAt (by simp)).hasFDerivAt
    rw [hAL] at h
    exact h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set G := hf.localInverse hf' hn
  have hG : ContDiffAt ℝ ∞ G (f u1) := hf.to_localInverse hf' hn
  have hleft : ∀ᶠ w in 𝓝 u1, G (f w) = w := (hf.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  refine ⟨fun v => G (A (X2 v)), ?_, ?_, ?_⟩
  · have hG' : ContDiffAt ℝ ∞ G (A (X2 u2)) := by rw [← heq]; exact hG
    exact hG'.comp u2 (A.contDiff.contDiffAt.comp u2 hX2)
  · change G (A (X2 u2)) = u1
    rw [← heq]; exact hleft.self_of_nhds
  · -- an open neighbourhood of u1 inside D1 on which G is a left inverse
    obtain ⟨W, hWsub, hWo, hu1W⟩ := mem_nhds_iff.mp (Filter.inter_mem hleft (hD1.mem_nhds hu1))
    have hind := hemb1.isInducing
    have hopenW : IsOpen {b : D1 | (b : Space d) ∈ W} := hWo.preimage continuous_subtype_val
    obtain ⟨O, hO, hOpre⟩ := hind.isOpen_iff.mp hopenW
    have hX1u1 : X1 u1 ∈ O := by
      have : (⟨u1, hu1⟩ : D1) ∈ {b : D1 | (b : Space d) ∈ W} := hu1W
      rw [← hOpre] at this; exact this
    have hX1U1 : X1 u1 ∈ U1 := by
      have : X1 u1 ∈ X1 '' D1 := mem_image_of_mem X1 hu1
      rw [himg1] at this; exact this.2
    have hcont : ContinuousAt X2 u2 := hX2.continuousAt
    have hev1 : ∀ᶠ v in 𝓝 u2, X2 v ∈ O ∩ U1 := hcont.preimage_mem_nhds
      ((hO.inter hU1).mem_nhds (by rw [← heq]; exact ⟨hX1u1, hX1U1⟩))
    filter_upwards [hev1, hD2.mem_nhds hu2] with v hv hvD
    have hS : X2 v ∈ S := by
      have : X2 v ∈ X2 '' D2 := mem_image_of_mem X2 hvD
      rw [himg2] at this; exact this.1
    have : X2 v ∈ X1 '' D1 := by rw [himg1]; exact ⟨hS, hv.2⟩
    obtain ⟨w, hwD, hwv⟩ := this
    have hwW : w ∈ W := by
      have : (⟨w, hwD⟩ : D1) ∈ (fun b : D1 => X1 b) ⁻¹' O := by
        show X1 w ∈ O; rw [hwv]; exact hv.1
      rw [hOpre] at this; exact this
    have hGw : G (f w) = w := (hWsub hwW).1
    change X2 v = X1 (G (A (X2 v)))
    rw [← hwv]
    change X1 w = X1 (G (f w))
    rw [hGw]


/-- The matrix of the derivative of a map of coordinate spaces. -/
def jacobianMatrix (φ : Space d → Space d) (v : Space d) : Square d :=
  fun i k => fderiv ℝ φ v (axis k) i

theorem first_comp {X : Space d → Space a} {φ : Space d → Space d} {v : Space d}
    (hX : DifferentiableAt ℝ X (φ v)) (hφ : DifferentiableAt ℝ φ v) (k : Fin d) :
    first (X ∘ φ) v k = ∑ i, fderiv ℝ φ v (axis k) i • first X (φ v) i := by
  unfold first
  rw [fderiv_comp v hX hφ, ContinuousLinearMap.comp_apply, Cartan.NormalTube.clm_apply_eq_sum]

section invariance

variable {X1 X2 : Space d → Space a} {φ : Space d → Space d} {u : Space d}

theorem first_of_transition (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) :
    ∀ᶠ v in 𝓝 u, ∀ k, first X2 v k = ∑ i, fderiv ℝ φ v (axis k) i • first X1 (φ v) i := by
  have hφev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ 2 φ v := hφ.eventually (by simp)
  have hX1ev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ 2 X1 (φ v) :=
    hφ.continuousAt.eventually (hX1.eventually (by simp))
  have hev' : ∀ᶠ v in 𝓝 u, X2 =ᶠ[𝓝 v] X1 ∘ φ := by
    have : X2 =ᶠ[𝓝 u] X1 ∘ φ := hev
    exact this.eventuallyEq_nhds
  filter_upwards [hφev, hX1ev, hev'] with v hφv hX1v hv k
  rw [← first_comp (hX1v.differentiableAt (by simp)) (hφv.differentiableAt (by simp)) k]
  unfold first
  rw [hv.fderiv_eq]

theorem metric_of_transition (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) :
    metric X2 u = (jacobianMatrix φ u)ᵀ * metric X1 (φ u) * jacobianMatrix φ u := by
  have hf := (first_of_transition hφ hX1 hev).self_of_nhds
  ext k l
  simp only [metric, hf, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem secondForm_of_transition (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) {w : Space a}
    (hw : ∀ i, ⟪first X1 (φ u) i, w⟫_ℝ = 0) :
    secondForm X2 u w = (jacobianMatrix φ u)ᵀ * secondForm X1 (φ u) w * jacobianMatrix φ u := by
  have hfev := first_of_transition hφ hX1 hev
  have hc1 : ContDiffAt ℝ ((1 : ℕ) + 1) φ u := hφ.of_le (by norm_num)
  have hX1' : ContDiffAt ℝ ((1 : ℕ) + 1) X1 (φ u) := hX1.of_le (by norm_num)
  ext k l
  -- the coefficient functions and the composed first derivatives
  set c : Fin d → Space d → ℝ := fun j v => fderiv ℝ φ v (axis l) j with hc
  set gj : Fin d → Space d → Space a := fun j v => first X1 (φ v) j with hgj
  have hcd : ∀ j, DifferentiableAt ℝ (c j) u := by
    intro j
    have h1 : ContDiffAt ℝ 1 (fun v => first φ v l) u := contDiffAt_first (m := 1) hc1 l
    have h2 : ContDiffAt ℝ 1 (fun v => (first φ v l) j) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff.contDiffAt.comp u
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff.contDiffAt.comp u h1)
    exact h2.differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ u := hφ.differentiableAt (by simp)
  have hgd : ∀ j, HasFDerivAt (gj j)
      ((fderiv ℝ (fun b => first X1 b j) (φ u)).comp (fderiv ℝ φ u)) u := by
    intro j
    have hX1j : DifferentiableAt ℝ (fun b => first X1 b j) (φ u) :=
      (contDiffAt_first (m := 1) hX1' j).differentiableAt (by simp)
    exact hX1j.hasFDerivAt.comp u hφd.hasFDerivAt
  have hsec : second X2 u k l = ∑ j, (first (c j) u k • first X1 (φ u) j +
      c j u • ∑ i, fderiv ℝ φ u (axis k) i • second X1 (φ u) i j) := by
    have heq : (fun v => first X2 v l) =ᶠ[𝓝 u] fun v => ∑ j, c j v • gj j v := by
      filter_upwards [hfev] with v hv
      rw [hv l]
    unfold second
    rw [first, heq.fderiv_eq]
    change first (fun v : Space d => ∑ j, c j v • gj j v) u k = _
    apply first_eq_of_line (DifferentiableAt.fun_sum fun j _ =>
      (hcd j).smul (hgd j).differentiableAt)
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_line (hcd j) k).smul (hasDerivAt_line (hgd j).differentiableAt k)
    simp only [zero_smul, add_zero] at this
    convert this using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
    congr 1
    congr 1
    unfold first
    rw [(hgd j).fderiv, ContinuousLinearMap.comp_apply]
    exact (Cartan.NormalTube.clm_apply_eq_sum (fderiv ℝ (fun b => first X1 b j) (φ u))
      (fderiv ℝ φ u (axis k))).symm
  simp only [secondForm, hsec, sum_inner, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    hw, mul_zero, zero_add, Matrix.mul_apply, Matrix.transpose_apply, jacobianMatrix]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hc]
  ring

theorem jacobianMatrix_isUnit (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) (hinj : Function.Injective (fderiv ℝ X2 u)) :
    IsUnit (jacobianMatrix φ u) := by
  have hf := (first_of_transition hφ hX1 hev).self_of_nhds
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro z1 z2 hz
  have key : ∀ z : Fin d → ℝ, fderiv ℝ X2 u (WithLp.toLp 2 z) =
      ∑ i, (jacobianMatrix φ u *ᵥ z) i • first X1 (φ u) i := by
    intro z
    rw [Cartan.NormalTube.clm_apply_eq_sum]
    change ∑ x, z x • first X2 u x = _
    simp only [hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, jacobianMatrix]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have h := hinj (a₁ := WithLp.toLp 2 z1) (a₂ := WithLp.toLp 2 z2) (by rw [key, key, hz])
  simpa using h

/-- The mean curvature against a vector normal to the first chart is invariant. -/
theorem mean_of_transition (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) (hinj : Function.Injective (fderiv ℝ X2 u))
    {w : Space a}
    (hw : ∀ i, ⟪first X1 (φ u) i, w⟫_ℝ = 0) :
    mean X2 u w = mean X1 (φ u) w := by
  set P := jacobianMatrix φ u
  have hP : IsUnit P := jacobianMatrix_isUnit hφ hX1 hev hinj
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPTd : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hPd
  unfold mean shape
  rw [metric_of_transition hφ hX1 hev, secondForm_of_transition hφ hX1 hev hw,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  set g := metric X1 (φ u)
  set B := secondForm X1 (φ u) w
  have e : P⁻¹ * (g⁻¹ * Pᵀ⁻¹) * (Pᵀ * B * P) = P⁻¹ * (g⁻¹ * B) * P := by
    have h1 : Pᵀ⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul _ hPTd
    calc P⁻¹ * (g⁻¹ * Pᵀ⁻¹) * (Pᵀ * B * P) = P⁻¹ * g⁻¹ * (Pᵀ⁻¹ * Pᵀ) * B * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (g⁻¹ * B) * P := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPd, Matrix.one_mul]

/-- Vectors normal to the second chart are normal to the first. -/
theorem normal_of_transition (hφ : ContDiffAt ℝ 2 φ u) (hX1 : ContDiffAt ℝ 2 X1 (φ u))
    (hev : ∀ᶠ v in 𝓝 u, X2 v = X1 (φ v)) (hinj : Function.Injective (fderiv ℝ X2 u))
    {w : Space a} (hw : ∀ k, ⟪first X2 u k, w⟫_ℝ = 0) (i : Fin d) :
    ⟪first X1 (φ u) i, w⟫_ℝ = 0 := by
  have hf := (first_of_transition hφ hX1 hev).self_of_nhds
  have hP : IsUnit (jacobianMatrix φ u) := jacobianMatrix_isUnit hφ hX1 hev hinj
  -- solve P z = e_i
  obtain ⟨z, hz⟩ : ∃ z : Fin d → ℝ, jacobianMatrix φ u *ᵥ z = Pi.single i 1 :=
    ⟨(jacobianMatrix φ u)⁻¹ *ᵥ Pi.single i 1, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
        Matrix.one_mulVec]⟩
  have hsum : ∑ k, z k • first X2 u k = first X1 (φ u) i := by
    simp only [hf, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ k, z k * fderiv ℝ φ u (axis k) j = (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
      intro j
      rw [← hz]
      simp only [Matrix.mulVec, dotProduct, jacobianMatrix]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [← Finset.sum_smul, this]
    simp [Pi.single_apply]
  rw [← hsum, sum_inner]
  exact Finset.sum_eq_zero fun k _ => by rw [inner_smul_left, hw k]; simp

end invariance

end Cartan.GaussianSection
