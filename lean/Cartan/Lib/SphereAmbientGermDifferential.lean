import Cartan.Defs

noncomputable section

open Manifold Filter Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Cartan.SphereAmbientGermDifferential

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim+1)) = dim+1) := ⟨by simp⟩

theorem smooth_from_coe {source target : ℕ} {map : Sphere source → Sphere target} {point : Sphere source}
    (smooth : ContMDiffAt (𝓡 source) 𝓘(ℝ, Vec (target+1)) ∞ (fun pos => (map pos).val) point) :
    ContMDiffAt (𝓡 source) (𝓡 target) ∞ map point := by
  rw [contMDiffAt_iff_target]
  refine ⟨tendsto_subtype_rng.mpr smooth.continuousAt, ?_⟩
  let pole := -(map point)
  let basis := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) target
    (ne_zero_of_mem_unit_sphere pole)).repr
  have inside : innerSL ℝ pole.val (map point).val ≠ 1 := by
    change ⟪-(map point).val,(map point).val⟫_ℝ ≠ 1
    norm_num [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  have stereo : ContDiffAt ℝ ∞ (stereoToFun pole.val) (map point).val :=
    contDiffOn_stereoToFun.contDiffAt ((isOpen_ne_fun (innerSL ℝ pole.val).continuous continuous_const).mem_nhds inside)
  have restricted := stereo.comp_contMDiffAt (f := fun pos : Sphere source => (map pos).val) smooth
  exact basis.contDiff.contDiffAt.comp_contMDiffAt (f := fun pos : Sphere source => stereoToFun pole.val (map pos).val) restricted

theorem of_ambient {source target : ℕ} {map : Sphere source → Sphere target} {point : Sphere source}
    {ambient : Vec (source+1) → Vec (target+1)} (smooth : ContDiffAt ℝ ∞ ambient point.val)
    (rank : Function.Injective (fderiv ℝ ambient point.val))
    (germ : (Subtype.val ∘ map) =ᶠ[𝓝 point] ambient ∘ Subtype.val) :
    ContMDiffAt (𝓡 source) (𝓡 target) ∞ map point ∧
      Function.Injective (mfderiv (𝓡 source) (𝓡 target) map point) := by
  have inc : ContMDiffAt (𝓡 source) 𝓘(ℝ, Vec (source+1)) ∞ Subtype.val point := contMDiff_coe_sphere point
  have lifted := smooth_from_coe ((smooth.comp_contMDiffAt inc).congr_of_eventuallyEq germ)
  refine ⟨lifted, ?_⟩
  have rankAmbient : Function.Injective (mfderiv 𝓘(ℝ, Vec (source+1)) 𝓘(ℝ, Vec (target+1)) ambient point.val) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm.injective.comp
      (rank.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective)
  have full : Function.Injective (mfderiv (𝓡 source) 𝓘(ℝ, Vec (target+1)) (Subtype.val ∘ map) point) := by
    rw [germ.mfderiv_eq, mfderiv_comp point (smooth.contMDiffAt.mdifferentiableAt (by simp)) (inc.mdifferentiableAt (by simp))]
    exact (tangentSpaceCast _ _ _).injective.comp (rankAmbient.comp (mfderiv_coe_sphere_injective point))
  have targetInc : ContMDiffAt (𝓡 target) 𝓘(ℝ, Vec (target+1)) ∞ Subtype.val (map point) := contMDiff_coe_sphere _
  rw [mfderiv_comp point (targetInc.mdifferentiableAt (by simp)) (lifted.mdifferentiableAt (by simp))] at full
  exact fun left right same => full (congrArg (mfderiv (𝓡 target) 𝓘(ℝ, Vec (target+1)) Subtype.val (map point)) same)

end Cartan.SphereAmbientGermDifferential
