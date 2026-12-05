import Cartan.Spec.folded_speed_zero_on_orbit_closure
import Cartan.Lib.RoundPatchFieldExtension

open Set Filter Topology

namespace Cartan.Proof

theorem folded_speed_zero_on_orbit_closure : Cartan.Spec.folded_speed_zero_on_orbit_closure := by
  intro dim graph surface surfaceEq closed speed smooth signed meridianZero
  have continuousSpeed : ContinuousOn speed (Round.inSpace surface) := by
    intro point member
    obtain ⟨patch, atPoint⟩ := closed.2.2 point member
    change Tendsto speed (𝓝[Round.inSpace surface] point) (𝓝 (speed point))
    rw [← PatchFieldExtension.map_chart_nhds atPoint, tendsto_map'_iff]
    simpa only [Function.comp_apply, atPoint.1] using (smooth point patch atPoint).continuousAt.tendsto
  have continuousOnSphere : ContinuousOn (fun point : Sphere (dim + 5) => speed point.val) surface :=
    continuousSpeed.comp continuous_subtype_val.continuousOn (fun point member => ⟨point, member, rfl⟩)
  have included : FoldedEndpointOrbitClosure.samples dim graph ⊆ surface := by
    rw [surfaceEq]
    exact subset_closure
  have sampleZero : EqOn (fun point : Sphere (dim + 5) => speed point.val) (fun _ => 0)
      (FoldedEndpointOrbitClosure.samples dim graph) := by
    intro point member
    have inSurface : point.val ∈ Round.inSpace surface := ⟨point, included member, rfl⟩
    obtain ⟨beta, betaMem, label, labelMem, axis, unitAxis, rotation, rotated⟩ := member
    calc
      speed point.val = speed (act rotation⁻¹ 1 point.val) := (signed.1 rotation⁻¹ 1 _ inSurface).symm
      _ = speed (Folded.meridianPoint axis (graph beta label)) := by
        rw [rotated, Polar.act_act, inv_mul_cancel, one_mul, FoldedOrbitSymmetries.act_identity]
      _ = 0 := meridianZero beta betaMem label labelMem axis unitAxis
  rintro _ ⟨point, member, rfl⟩
  exact sampleZero.of_subset_closure continuousOnSphere continuousOn_const included surfaceEq.subset member

end Cartan.Proof
