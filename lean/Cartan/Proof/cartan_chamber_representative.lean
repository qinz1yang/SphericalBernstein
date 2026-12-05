import Cartan.Spec.cartan_chamber_representative
import Cartan.Lib.PolarSectionCoordinateBlocks
import Cartan.Lib.PolarOrthogonalActions
import Cartan.Lib.PolarOrderedDiagonalization
import Cartan.Lib.PolarDiagonalRecovery

noncomputable section

namespace Cartan.Proof

open Cartan.Polar Cartan.Round

theorem cartan_chamber_representative : Cartan.Spec.cartan_chamber_representative := by
  intro dim hdim point
  let blocks := coordinates dim point.val
  obtain ⟨values, rotation, hordered, hsum, hdiag⟩ := exists_ordered_rotation blocks.snd.fst
  let coord := coordOfValues values ‖blocks.fst‖ blocks.snd.snd
  have hvalues : eigenvalues coord = values := eigenvalues_coordOfValues hsum _ _
  have hradius : coord 2 = ‖blocks.fst‖ := rfl
  obtain ⟨orthogonal, haxial⟩ := exists_axial_orthogonal blocks.fst (axialRay dim (coord 2))
    (by rw [norm_axialRay hdim, hradius, abs_of_nonneg (norm_nonneg _)])
  have hact : act rotation orthogonal point.val = sectionPoint dim coord :=
    (act_eq_section_iff rotation orthogonal point.val coord).mpr
      ⟨haxial, hvalues.symm ▸ hdiag, rfl⟩
  have hunit : ‖coord‖ = 1 := calc
    ‖coord‖ = ‖sectionPoint dim coord‖ := (norm_sectionPoint hdim coord).symm
    _ = ‖act rotation orthogonal point.val‖ := congrArg norm hact.symm
    _ = ‖point.val‖ := norm_polar_act _ _ _
    _ = 1 := mem_sphere_zero_iff_norm.mp point.property
  refine ⟨coord, ⟨⟨hvalues.symm ▸ hordered, hradius.symm ▸ norm_nonneg _⟩,
    hunit, rotation, orthogonal, hact⟩, ?_⟩
  rintro other ⟨hchamber, _, otherRotation, otherOrthogonal, heq⟩
  obtain ⟨hax, hmat, hheight⟩ := (act_eq_section_iff otherRotation otherOrthogonal point.val other).mp heq
  have hrad : other 2 = ‖blocks.fst‖ := calc
    other 2 = |other 2| := (abs_of_nonneg hchamber.2).symm
    _ = ‖axialRay dim (other 2)‖ := (norm_axialRay hdim _).symm
    _ = ‖WithLp.toLp 2 (otherOrthogonal.val.mulVec blocks.fst.ofLp)‖ := congrArg norm hax.symm
    _ = _ := norm_axial_orthogonal _ _
  have hvals : eigenvalues other = values := by
    apply ordered_values_unique hchamber.1 hordered
    rw [← hmat, ← hdiag, charpoly_polar_conjugate, charpoly_polar_conjugate]
  calc
    other = coordOfValues (eigenvalues other) (other 2) (other 3) := (coordOfValues_eigenvalues other).symm
    _ = coord := by rw [hvals, hrad, ← hheight]

end Cartan.Proof
