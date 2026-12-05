import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedReflectionBinding
import Cartan.Lib.PolarActionLinearIsometry

noncomputable section

open Set Matrix

namespace Cartan.FoldedEndpointOrbitClosure

open Folded SharpContinuation Polar FoldedOrbitSymmetries

def samples (dim : ℕ) (physical : Field (Vec 4)) : Set (Sphere (dim + 5)) :=
  {point | ∃ beta ∈ Ioo (0 : ℝ) (Real.pi / 2), ∃ label ∈ labels,
    point ∈ meridianOrbit dim (physical beta label)}

private def move {dim : ℕ} (rotation : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) (point : Sphere (dim + 5)) : Sphere (dim + 5) :=
  ⟨act rotation orthogonal point.val, mem_sphere_zero_iff_norm.mpr
    ((norm_polar_act rotation orthogonal _).trans (mem_sphere_zero_iff_norm.mp point.property))⟩

private theorem move_closure {dim : ℕ} (physical : Field (Vec 4))
    (rotation : specialOrthogonalGroup (Fin 3) ℝ) (orthogonal : orthogonalGroup (Fin dim) ℝ) :
    MapsTo (move rotation orthogonal) (closure (samples dim physical)) (closure (samples dim physical)) := by
  apply MapsTo.closure
  · rintro point ⟨beta, hb, label, hl, axis, ha, innerRot, hp⟩
    refine ⟨beta, hb, label, hl, _, (norm_axial_orthogonal orthogonal axis).trans ha,
      rotation * innerRot, ?_⟩
    change act rotation orthogonal point.val = _
    rw [hp, act_act, mul_one, act_meridian]
  · exact ((actLinearIsometry rotation orthogonal).continuous.comp continuous_subtype_val).subtype_mk _

theorem invariant_closure (dim : ℕ) (physical : Field (Vec 4)) :
    invariant (closure (samples dim physical)) := by
  intro rotation orthogonal
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨point, hp, rfl⟩, rfl⟩
    exact ⟨_, move_closure physical rotation orthogonal hp, rfl⟩
  · rintro _ ⟨point, hp, rfl⟩
    refine ⟨_, ⟨_, move_closure physical rotation⁻¹ orthogonal⁻¹ hp, rfl⟩, ?_⟩
    change act rotation orthogonal (act rotation⁻¹ orthogonal⁻¹ point.val) = _
    rw [act_act, mul_inv_cancel, mul_inv_cancel, act_identity]

theorem reflection_closure (dim : ℕ) (physical : Field (Vec 4))
    (signed : ∀ beta label, label ∈ labels → physical beta (-label) = FoldedLabelReflection.mirror (physical beta label)) :
    sigma '' closure (samples dim physical) = closure (samples dim physical) := by
  have maps : MapsTo sigma (samples dim physical) (samples dim physical) := by
    rintro point ⟨beta, hb, label, hl, axis, ha, rotation, hp⟩
    obtain ⟨reorder, heq⟩ := FoldedReflectionBinding.reflected_meridian axis (physical beta label)
    refine ⟨beta, hb, -label, ⟨by linarith [hl.2], by linarith [hl.1]⟩, axis, ha, rotation * reorder, ?_⟩
    change reflection dim point.val = _
    rw [hp, reflection_act, heq, act_act, one_mul, signed beta label hl]
  have closedMaps := maps.closure (continuous_sigma dim)
  exact closedMaps.image_subset.antisymm fun point hp => ⟨sigma point, closedMaps hp, sigma_involutive dim point⟩

theorem solution_invariant {dim : ℕ} {sectionMap : Field (Vec 4)} {force time map height}
    (solution : Solution dim sectionMap force time map height) : invariant (range map) := by
  rw [solution.image]
  exact invariant_closure dim _

theorem endpoint_trace {dim : ℕ} (hd : 0 < dim) {sectionMap : Field (Vec 4)} {force map height}
    (solution : Solution dim sectionMap force 1 map height) {beta label : ℝ} (inside : interior beta label) :
    (physicalGeometry dim (physicalAngularGraph (parameter dim) sectionMap height) beta label).trace = 0 := by
  let axis : Vec dim := EuclideanSpace.single ⟨0,hd⟩ 1
  simpa only [sub_self, zero_mul] using solution.trace beta label inside axis (by simp [axis])

end Cartan.FoldedEndpointOrbitClosure
