import Cartan.Lib.RoundNormalTube
import Cartan.Lib.RoundSphereFlow

/-!
The image of a smooth embedding of a compact manifold into a round sphere is a closed regular
hypersurface in the sense of `Cartan.Round.ClosedSurface`.
-/

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.RoundVar

open Cartan.Round

theorem injective_of_mfderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (h : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) : Function.Injective (fderiv ℝ f x) := by
  rw [mfderiv_eq_fderiv] at h
  intro v w hvw
  have := @h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w) (by simp [hvw])
  simpa using this

theorem closedSurface_of_embedding (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (modelWithCornersSelf ℝ (Space n)) smoothOrder M]
    [T2Space M] [CompactSpace M] [Nonempty M] (e : M → Cartan.Sphere (n + 1))
    (he : Cartan.Round.Embedding e) : ClosedSurface n (Set.range e) := by
  have hcont : Continuous e := he.isEmbedding.continuous
  refine ⟨range_nonempty e, isCompact_range hcont, ?_⟩
  rintro y ⟨p, ⟨x, rfl⟩, rfl⟩
  set φ := chartAt (Space n) x
  have hφatlas : φ ∈ atlas (Space n) M := chart_mem_atlas _ x
  set X : Space n → Space (n + 2) := fun b => ((e (φ.symm b) : Cartan.Sphere (n + 1)) : Space (n + 2))
  refine ⟨⟨X, φ x⟩, ?_, φ.target, mem_chart_target _ x, ?_⟩
  · show ((e (φ.symm (φ x)) : Cartan.Sphere (n + 1)) : Space (n + 2)) = _
    rw [φ.left_inv (mem_chart_source _ x)]
  refine ⟨φ.open_target, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    exact (contMDiff_coe_sphere (n := n + 1)).comp_contMDiffOn (he.contMDiff.comp_contMDiffOn h1)
  · -- injective derivative
    intro b hb
    apply injective_of_mfderiv_eq
    have hsymm : MDifferentiableAt 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ.symm b :=
      mdifferentiableAt_atlas_symm hφatlas hb
    have he' : MDifferentiableAt 𝓘(ℝ, Space n) (𝓡 (n + 1)) e (φ.symm b) :=
      he.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hv : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, Space (n + 2))
        ((↑) : Cartan.Sphere (n + 1) → Space (n + 2)) (e (φ.symm b)) :=
      (contMDiff_coe_sphere (m := ∞) (n := n + 1)).contMDiffAt.mdifferentiableAt (by simp)
    have hX : X = ((↑) : Cartan.Sphere (n + 1) → Space (n + 2)) ∘ (e ∘ φ.symm) := rfl
    rw [hX, mfderiv_comp b hv (he'.comp b hsymm), mfderiv_comp b he' hsymm]
    have hinv := (mdifferentiable_chart (I := 𝓘(ℝ, Space n)) x).comp_symm_deriv hb
    have hinj3 : Function.Injective (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ.symm b) := by
      intro v w hvw
      have h1 : mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ (φ.symm b)
          (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ.symm b v) = v := by
        have := congrArg (fun L : TangentSpace 𝓘(ℝ, Space n) b →L[ℝ]
          TangentSpace 𝓘(ℝ, Space n) b => L v) hinv
        exact this
      have h2 : mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ (φ.symm b)
          (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) φ.symm b w) = w := by
        have := congrArg (fun L : TangentSpace 𝓘(ℝ, Space n) b →L[ℝ]
          TangentSpace 𝓘(ℝ, Space n) b => L w) hinv
        exact this
      rw [← h1, ← h2, hvw]
    have hinj2 : Function.Injective (mfderiv 𝓘(ℝ, Space n) (𝓡 (n + 1)) e (φ.symm b)) :=
      he.isImmersion.mfderiv_injective (by simp) _
    have hinj1 := mfderiv_coe_sphere_injective (n := n + 1) (E := Space (n + 2)) (e (φ.symm b))
    exact hinj1.comp (hinj2.comp hinj3)
  · -- topological embedding
    have h1 : Topology.IsEmbedding (fun b : φ.target => ((φ.toHomeomorphSourceTarget.symm b) : M)) :=
      Topology.IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.symm.isEmbedding
    have h2 := Topology.IsEmbedding.subtypeVal.comp (he.isEmbedding.comp h1)
    convert h2 using 1
    funext b
    rfl
  · -- relatively open image
    obtain ⟨U, hU, hUe⟩ := he.isEmbedding.isInducing.isOpen_iff.1 φ.open_source
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
    refine ⟨W, hW, ?_⟩
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hs : φ.symm b ∈ φ.source := φ.map_target hb
      refine ⟨⟨e (φ.symm b), ⟨φ.symm b, rfl⟩, rfl⟩, ?_⟩
      have : e (φ.symm b) ∈ U := by
        have : φ.symm b ∈ e ⁻¹' U := by rw [hUe]; exact hs
        exact this
      rw [← hWU] at this
      exact this
    · rintro ⟨⟨q, ⟨x', rfl⟩, rfl⟩, hzW⟩
      have hxU : e x' ∈ U := by rw [← hWU]; exact hzW
      have hx' : x' ∈ φ.source := by
        have : x' ∈ e ⁻¹' U := hxU
        rw [hUe] at this
        exact this
      exact ⟨φ x', φ.map_source hx', by simp [X, φ.left_inv hx']⟩

end Cartan.RoundVar
