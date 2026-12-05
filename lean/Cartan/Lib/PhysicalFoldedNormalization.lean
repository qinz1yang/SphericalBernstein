import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.RoundSphereFlow

noncomputable section

open Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalFoldedNormalization

theorem direction_smooth {dom size : ℕ} {field : Vec dom → Vec size} {point : Vec dom}
    (smooth : ContDiffAt ℝ ∞ field point) (nonzero : field point ≠ 0) :
    ContDiffAt ℝ ∞ (fun pos => direction (field pos)) point :=
  ((smooth.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul smooth

theorem sphere_perpendicular {dim size : ℕ} {field : Vec (dim+1) → Vec size} {point : Sphere dim}
    {test : Vec size} (smooth : ContDiffAt ℝ ∞ field point.val) (nonzero : field point.val ≠ 0)
    (radius : ⟪test,field point.val⟫_ℝ = 0)
    (tangent : ∀ vel, ⟪point.val,vel⟫_ℝ = 0 → ⟪test, fderiv ℝ field point.val vel⟫_ℝ = 0)
    (velocity : TangentSpace (𝓡 dim) point) :
    ⟪direction test, mfderiv (𝓡 dim) 𝓘(ℝ, Vec size) (fun source : Sphere dim => direction (field source.val)) point velocity⟫_ℝ = 0 := by
  let inc : Sphere dim → Vec (dim+1) := Subtype.val
  let vel : Vec (dim+1) := mfderiv (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) inc point velocity
  have hi : ContMDiffAt (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) ∞ inc point := contMDiff_coe_sphere point
  have inside : vel ∈ (ℝ ∙ point.val)ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := dim) point]
    exact ⟨velocity,rfl⟩
  have hp := tangent vel (Submodule.mem_orthogonal_singleton_iff_inner_right.mp inside)
  let scale (pos : Vec (dim+1)) := ‖field pos‖⁻¹
  have ds : DifferentiableAt ℝ scale point.val := ((smooth.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).differentiableAt (by simp)
  have dn := ds.hasFDerivAt.smul (smooth.differentiableAt (by simp)).hasFDerivAt
  let unitMap (pos : Vec (dim+1)) := direction (field pos)
  change HasFDerivAt unitMap _ point.val at dn
  have sm : ContDiffAt ℝ ∞ unitMap point.val := direction_smooth smooth nonzero
  change ⟪direction test, mfderiv (𝓡 dim) 𝓘(ℝ, Vec size) (unitMap ∘ inc) point velocity⟫_ℝ = 0
  rw [mfderiv_comp_apply point (sm.contMDiffAt.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  change ⟪‖test‖⁻¹ • test, fderiv ℝ unitMap point.val vel⟫_ℝ = 0
  rw [dn.fderiv]
  simp [real_inner_smul_left, real_inner_smul_right, inner_add_right, hp, radius]

end Cartan.PhysicalFoldedNormalization
