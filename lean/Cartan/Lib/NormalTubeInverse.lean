import Mathlib

/-!
Inverse function theorem on neighbourhoods: a smooth map with invertible derivative is injective
near a point, open there, and has a smooth inverse on the image; a smooth injective map with
invertible derivative everywhere has a smooth inverse on its (open) image.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.NormalTube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_open_inverse {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x₀ : E} (hx₀ : x₀ ∈ U) (L : E ≃L[ℝ] F) (hL : HasFDerivAt f (L : E →L[ℝ] F) x₀) :
    ∃ W : Set E, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ InjOn f W ∧
      (∀ V ⊆ W, IsOpen V → IsOpen (f '' V)) ∧
      ∃ g : F → E, (∀ x ∈ W, g (f x) = x) ∧ ContDiffOn ℝ ∞ g (f '' W) := by
  have hfx : ContDiffAt ℝ ∞ f x₀ := hf.contDiffAt (hU.mem_nhds hx₀)
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] F) x₀ := hfx.hasStrictFDerivAt' hL (by simp)
  set e := hs.toOpenPartialHomeomorph f with he
  have hecoe : (e : E → F) = f := hs.toOpenPartialHomeomorph_coe
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  set V := U ∩ fderiv ℝ f ⁻¹' range (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (M₁ := E) (M₂ := F))
  have hVo : IsOpen V := hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hx₀V : x₀ ∈ V := ⟨hx₀, ⟨L, hL.fderiv.symm⟩⟩
  refine ⟨e.source ∩ V, e.open_source.inter hVo, ⟨hs.mem_toOpenPartialHomeomorph_source, hx₀V⟩,
    fun x hx => hx.2.1, ?_, ?_, e.symm, ?_, ?_⟩
  · rw [← hecoe]; exact e.injOn.mono inter_subset_left
  · intro W hW hWo
    rw [← hecoe]
    exact e.isOpen_image_of_subset_source hWo (hW.trans inter_subset_left)
  · intro x hx
    have := e.left_inv hx.1
    rwa [hecoe] at this
  · rintro y ⟨x, hx, rfl⟩
    have hxs : x ∈ e.source := hx.1
    obtain ⟨M, hM⟩ := hx.2.2
    have hfxd : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx.2.1)
    have hdiff : DifferentiableAt ℝ f x := hfxd.differentiableAt (by simp)
    have hsymm : e.symm (f x) = x := by rw [← hecoe]; exact e.left_inv hxs
    have htarget : f x ∈ e.target := by rw [← hecoe]; exact e.map_source hxs
    apply ContDiffAt.contDiffWithinAt
    refine e.contDiffAt_symm (f₀' := M) htarget ?_ ?_
    · rw [hsymm, hecoe, hM]; exact hdiff.hasFDerivAt
    · rw [hsymm, hecoe]; exact hfxd

theorem contDiffOn_inverse_of_injOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hder : ∀ x ∈ U, ∃ L : E ≃L[ℝ] F, HasFDerivAt f (L : E →L[ℝ] F) x)
    {g : F → E} (hg : ∀ x ∈ U, g (f x) = x) :
    IsOpen (f '' U) ∧ ContDiffOn ℝ ∞ g (f '' U) := by
  have key : ∀ x ∈ U, ∃ W : Set E, IsOpen (f '' W) ∧ x ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ g (f '' W) := by
    intro x hx
    obtain ⟨L, hL⟩ := hder x hx
    obtain ⟨W, hWo, hxW, hWU, _, himg, g', hg', hg'c⟩ := exists_open_inverse hU hf hx L hL
    refine ⟨W, himg W subset_rfl hWo, hxW, hWU, hg'c.congr ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hg z (hWU hz), hg' z hz]
  constructor
  · rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨W, hWo, hxW, hWU, _⟩ := key x hx
    exact ⟨f '' W, image_mono hWU, hWo, mem_image_of_mem f hxW⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨W, hWo, hxW, hWU, hc⟩ := key x hx
    exact ((hc (f x) (mem_image_of_mem f hxW)).contDiffAt
      (hWo.mem_nhds (mem_image_of_mem f hxW))).contDiffWithinAt

end Cartan.NormalTube
