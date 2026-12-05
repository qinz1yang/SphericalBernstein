import Cartan.Proof.cartan_invariant_hyperplane_normal_sign
import Cartan.Proof.cartan_normal_sign_forces_scalar_equator

namespace Cartan.Polar

theorem invariant_greatSphere_eq_equator {dim : ℕ} (hdim : 2 ≤ dim)
    {surface : Set (Sphere (dim + 5))} (invariance : Invariant dim surface)
    (great : greatSphere surface) : surface = equator dim := by
  obtain ⟨normal, nonzero, rfl⟩ := great
  exact Proof.cartan_normal_sign_forces_scalar_equator dim hdim normal nonzero
    (Proof.cartan_invariant_hyperplane_normal_sign dim normal nonzero invariance)

end Cartan.Polar
