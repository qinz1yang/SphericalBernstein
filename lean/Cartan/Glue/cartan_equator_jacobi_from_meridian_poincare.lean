import Cartan.Spec.cartan_equator_jacobi_from_meridian_poincare
import Cartan.Spec.cartan_equator_jacobi_green_identity
import Cartan.Spec.cartan_equator_folded_weyl_integral
import Cartan.Spec.cartan_equator_meridian_profile_trace
import Cartan.Spec.cartan_equator_meridian_dirichlet_density
import Cartan.Spec.cartan_equator_meridian_radial_square
import Cartan.Spec.cartan_equator_meridian_integrated_gap

namespace Cartan.Glue

theorem cartan_equator_jacobi_from_meridian_poincare :
    Cartan.Spec.cartan_equator_jacobi_green_identity →
    Cartan.Spec.cartan_equator_folded_weyl_integral →
    Cartan.Spec.cartan_equator_meridian_profile_trace →
    Cartan.Spec.cartan_equator_meridian_dirichlet_density →
    Cartan.Spec.cartan_equator_meridian_radial_square →
    Cartan.Spec.cartan_equator_meridian_integrated_gap →
    Cartan.Spec.cartan_equator_jacobi_from_meridian_poincare := by
  intro green weyl trace metric square integrated gap dim hdim speed signed
  let density := EquatorChamber.energyDensity dim speed
  let test := EquatorChamber.profile dim speed
  obtain ⟨hcontinuous, hjacobi⟩ := green dim speed signed.1
  obtain ⟨factor, hfactor, harea⟩ := weyl dim hdim
  obtain ⟨hsmooth, hseam⟩ := trace dim hdim speed signed
  obtain ⟨haction, hreflection, hmetric⟩ := metric dim hdim speed signed
  have hrestrict : chamberIntegral (EquatorChamber.weightedProfile dim density) =
      chamberIntegral (EquatorChamber.physicalDensity dim test) := by
    apply intervalIntegral.integral_congr
    intro beta hbeta
    apply intervalIntegral.integral_congr
    intro angle hangle
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hbeta
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)] at hangle
    exact hmetric beta hbeta angle hangle
  rw [hjacobi, harea density hcontinuous haction hreflection, hrestrict, square dim hdim test hsmooth]
  exact mul_nonneg hfactor.le (integrated gap dim test hsmooth hseam)

end Cartan.Glue
