import Cartan.Spec.cartan_equator_folded_weyl_integral
import Cartan.Spec.cartan_equator_horizontal_cone_area
import Cartan.Spec.cartan_equator_axial_cone_join
import Cartan.Spec.cartan_matrix_cubic_power_laplacian
import Cartan.Spec.cartan_matrix_cubic_even_sphere_moments
import Cartan.Spec.cartan_folded_cubic_angle_quadrature
import Cartan.Spec.cartan_equator_folded_cubic_slice_profile

namespace Cartan.Glue

open Cartan.EquatorChamber Cartan.EquatorWeyl

theorem cartan_equator_folded_weyl_integral :
    Cartan.Spec.cartan_equator_horizontal_cone_area →
    Cartan.Spec.cartan_equator_axial_cone_join →
    Cartan.Spec.cartan_matrix_cubic_power_laplacian →
    Cartan.Spec.cartan_matrix_cubic_even_sphere_moments →
    Cartan.Spec.cartan_folded_cubic_angle_quadrature →
    Cartan.Spec.cartan_equator_folded_cubic_slice_profile →
    Cartan.Spec.cartan_equator_folded_weyl_integral := by
  intro area join laplace moments quadrature readout dim hdim
  obtain ⟨areaScale, hareaPos, harea⟩ := area dim hdim
  obtain ⟨axialMass, haxialPos, hjoin⟩ := join dim hdim
  obtain ⟨mass, hmass, hmom⟩ := moments laplace
  refine ⟨areaScale * axialMass * (3 * mass), by positivity, ?_⟩
  intro field hcont hact hreflect
  have hslices := readout dim hdim field hcont hact hreflect
  have hbeta : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [harea field hcont, hjoin field hcont (hact 1)]
  unfold chamberIntegral
  have hs := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun beta => (angularWeight dim beta * Real.sin beta ^ 2) *
      directionIntegral 5 (fun point => field (slicePoint dim beta point.val)))
    (g := fun beta => (3 * mass) * ∫ angle in (0 : ℝ)..(Real.pi / 6),
      weightedProfile dim field beta angle) (by
      intro beta hb
      rw [Set.uIcc_of_le hbeta] at hb
      obtain ⟨hprofile, hpoint⟩ := hslices beta hb
      dsimp only
      rw [funext hpoint, quadrature mass hmass hmom _ hprofile]
      have hweight : (∫ angle in (0 : ℝ)..(Real.pi / 6), weightedProfile dim field beta angle) =
          (angularWeight dim beta * Real.sin beta ^ 2) * ∫ angle in (0 : ℝ)..(Real.pi / 6),
            Real.cos (3 * angle) * profile dim field beta angle := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro angle _
        dsimp only [weightedProfile]
        ring
      rw [hweight]
      ring)
  rw [hs, intervalIntegral.integral_const_mul]
  ring

end Cartan.Glue
