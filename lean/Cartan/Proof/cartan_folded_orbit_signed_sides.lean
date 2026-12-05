import Cartan.Spec.cartan_folded_orbit_signed_sides
import Cartan.Proof.cartan_coorientation_side_exchange
import Cartan.Lib.FoldedReflectionBinding
import Cartan.Lib.RoundReflectionNormalSign
import Cartan.Lib.RoundSphereNormalCover

open Set

namespace Cartan.Proof

theorem cartan_folded_orbit_signed_sides : Cartan.Spec.cartan_folded_orbit_signed_sides := by
  intro data dim lower rows
  dsimp only
  let param : ℝ := 3 / ((dim : ℝ) - 1)
  let surface := Folded.orbitImage dim (Folded.dilatedSection param (Folded.roundSection data rows))
  intro image
  change invariant surface ∧ exchangesSides surface
  refine ⟨FoldedOrbitSymmetries.orbit_invariant dim _, ?_⟩
  obtain ⟨embedding, smooth, imageEq⟩ := image
  change range embedding = surface at imageEq
  letI : SimplyConnectedSpace (Sphere (dim + 4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  have closed : Round.ClosedSurface (dim + 4) surface := imageEq ▸ RoundVar.closedSurface_of_embedding _ _ embedding smooth
  have connected : IsConnected surface := imageEq ▸ isConnected_range smooth.isEmbedding.continuous
  have preserves : sigma '' surface = surface := FoldedReflectionBinding.sigma_preserves data rows param
  obtain ⟨normal, cont, unit⟩ := RoundSphereNormalCover.sphere_embedding_normal (dim := dim + 4) (by omega) embedding smooth
  rw [imageEq] at cont unit
  have positive : 0 < param := by
    have large : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  exact cartan_coorientation_side_exchange dim (by omega) surface normal closed connected preserves unit
    (RoundReflectionNormalSign.normal_reverses closed connected preserves cont unit
      (fun _ => FoldedReflectionBinding.axial_in_surface data rows positive)
      (FoldedReflectionBinding.exists_fixed dim (by omega)))

end Cartan.Proof
