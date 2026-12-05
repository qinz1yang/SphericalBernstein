import Cartan.Lib.FoldedSmoothCenters
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Set Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.FoldedOrbitSymmetries

open Folded Polar

theorem act_identity {dim : ℕ} (point : Vec (dim + 6)) : act 1 1 point = point := by
  apply (coordinates dim).injective
  rw [coordinates_act]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec _) = _
    simp
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      change (1 : Mat) * _ * (1 : Mat)ᵀ = _
      simp
    · rfl

theorem act_meridian {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (axis : Vec dim) (sample : Vec 4) :
    act rotation orthogonal (meridianPoint axis sample) =
      act rotation 1 (meridianPoint (WithLp.toLp 2 (orthogonal.val.mulVec axis.ofLp)) sample) := by
  apply (coordinates dim).injective
  simp only [coordinates_act, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change WithLp.toLp 2 (orthogonal.val.mulVec (sample 2 • axis.ofLp)) =
      WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec (sample 2 • orthogonal.val.mulVec axis.ofLp))
    rw [Matrix.mulVec_smul, Matrix.one_mulVec]
  · rfl

theorem act_mem_orbit {dim : ℕ} (physical : Field (Vec 4)) (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) {point : Sphere (dim + 5)}
    (member : point ∈ orbitImage dim physical) :
    act rotation orthogonal point.val ∈ Subtype.val '' orbitImage dim physical := by
  obtain ⟨beta, hb, label, hl, axis, normAxis, innerRot, hp⟩ := member
  let target : Sphere (dim + 5) := ⟨_, mem_sphere_zero_iff_norm.mpr
    ((norm_polar_act rotation orthogonal point.val).trans (mem_sphere_zero_iff_norm.mp point.property))⟩
  refine ⟨target, ⟨beta, hb, label, hl, _, (norm_axial_orthogonal orthogonal axis).trans normAxis,
    rotation * innerRot, ?_⟩, rfl⟩
  change act rotation orthogonal point.val = _
  rw [hp, act_act, mul_one, act_meridian]

theorem orbit_invariant (dim : ℕ) (physical : Field (Vec 4)) : invariant (orbitImage dim physical) := by
  intro rotation orthogonal
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨point, member, rfl⟩, rfl⟩
    exact act_mem_orbit physical rotation orthogonal member
  · rintro _ ⟨point, member, rfl⟩
    refine ⟨_, act_mem_orbit physical rotation⁻¹ orthogonal⁻¹ member, ?_⟩
    rw [act_act, mul_inv_cancel, mul_inv_cancel, act_identity]

end Cartan.FoldedOrbitSymmetries
