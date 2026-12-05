import Cartan.Spec.cartan_equator_jacobi_green_identity
import Cartan.Lib.EquatorChamberNormalExtension
import Cartan.Proof.cartan_equator_jacobi_green_identity.Comparison
import Cartan.Proof.cartan_equator_rotation_green_pairing

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Round Polar EquatorChamber EquatorChamberExtension EquatorGreenComparison

theorem cartan_equator_jacobi_green_identity : Cartan.Spec.cartan_equator_jacobi_green_identity := by
  intro dim speed smooth
  let field := normalExtension dim speed
  have agree : EqOn field speed (inSpace (equator dim)) := fun _ member => normalExtension_eq member
  have twiceSmooth (point) (member : point ∈ inSpace (equator dim)) : ContDiffAt ℝ 2 field point :=
    (normalExtension_contDiffAt smooth member).of_le (by simp)
  have trace (point) (member : point ∈ inSpace (equator dim)) :
      equatorPatchJacobi dim speed point = equatorRotationLaplacian dim field point + ((dim : ℝ) + 4) * field point :=
    (patchJacobi_eq_of_eqOn agree.symm member).trans
      (cartan_equator_jacobi_rotation_trace dim field point member (twiceSmooth point member))
  have density (point) (member : point ∈ inSpace (equator dim)) :
      equatorEnergyDensity dim field point = energyDensity dim speed point := by
    obtain ⟨radial, vertical⟩ := normalExtension_fderiv_normals smooth member
    change equatorSlopeSq dim field point - ((dim : ℝ) + 4) * field point ^ 2 =
      ‖fderiv ℝ field point‖ ^ 2 - ((dim : ℝ) + 4) * speed point ^ 2
    rw [rotationSlope_of_tangent_derivative field member radial vertical, agree member]
  refine ⟨energyDensity_continuousOn smooth, ?_⟩
  change -equatorIntegral dim (fun point => speed point * equatorPatchJacobi dim speed point) =
    equatorIntegral dim (energyDensity dim speed)
  calc
    _ = -equatorIntegral dim (fun point => field point * equatorPatchJacobi dim speed point) :=
      congrArg Neg.neg (EquatorRotationGreen.eqI_congr (fun _ member => congrArg₂ (· * ·) (agree member).symm rfl))
    _ = equatorIntegral dim (equatorEnergyDensity dim field) :=
      (cartan_equator_rotation_green_pairing dim field (equatorPatchJacobi dim speed)
        (EquatorLatitudeArea.equator_area_finite dim) twiceSmooth trace).symm
    _ = _ := EquatorRotationGreen.eqI_congr density

end Cartan.Proof
