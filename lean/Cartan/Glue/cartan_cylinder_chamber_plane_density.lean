import Cartan.Spec.cartan_cylinder_chamber_plane_density
import Cartan.Spec.cartan_cylinder_chamber_jet_seminorm
import Cartan.Spec.cartan_cylinder_smooth_seam_approximation
import Cartan.Spec.cartan_cylinder_smooth_seam_cutoff
import Cartan.Spec.cartan_cylinder_logarithmic_focal_cutoff
import Cartan.Spec.cartan_cylinder_controlled_jet_polarization
import Cartan.Spec.spectral_negative_plane_seminorm_density

namespace Cartan.Glue

open CylinderChamberEnergy

theorem cartan_cylinder_chamber_plane_density :
    Cartan.Spec.cartan_cylinder_chamber_jet_seminorm →
    Cartan.Spec.cartan_cylinder_smooth_seam_approximation →
    Cartan.Spec.cartan_cylinder_smooth_seam_cutoff →
    Cartan.Spec.cartan_cylinder_logarithmic_focal_cutoff →
    Cartan.Spec.cartan_cylinder_controlled_jet_polarization →
    Cartan.Spec.spectral_negative_plane_seminorm_density →
    Cartan.Spec.cartan_cylinder_chamber_plane_density := by
  intro seminorm regularize cutSeam cutFocal polarize transfer moving param shift hparam control count source
  obtain ⟨size, hsize⟩ := seminorm param hparam
  obtain ⟨pairing, diagonal, bound, hbound, estimate⟩ := polarize moving param shift hparam control
  have triangle (first middle last : MovingWindowForms.lipschitzTests) :
      size (first - last) ≤ size (first - middle) + size (middle - last) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add size (first - middle) (middle - last)
  have dense (test : MovingWindowForms.lipschitzTests) (tolerance : ℝ) (positive : 0 < tolerance) :
      ∃ approx : Folded.chamberTests, size (test - inclusion approx) < tolerance := by
    have third : 0 < tolerance / 3 := by linarith
    obtain ⟨smooth, hsmooth, first⟩ := regularize param hparam test _ third
    obtain ⟨lower, hlower, support, second⟩ := cutSeam param hparam smooth hsmooth _ third
    obtain ⟨both, last⟩ := cutFocal param hparam lower hlower support _ third
    refine ⟨both, ?_⟩
    have outer := triangle test smooth (inclusion both)
    have inner := triangle smooth lower (inclusion both)
    simp only [hsize] at outer inner ⊢
    linarith
  have bounded (first second : MovingWindowForms.lipschitzTests) :
      |pairing first second| ≤ bound * size first * size second := by
    simpa only [hsize] using estimate first second
  have neg := transfer _ _ size pairing inclusion bound hbound bounded dense count (by
    simpa only [diagonal] using source)
  obtain ⟨plane, finite, dimension, strict⟩ := neg
  refine ⟨plane, finite, dimension, ?_⟩
  intro test htest nonzero
  have negative := strict test htest nonzero
  change pairing (inclusion test) (inclusion test) < 0 at negative
  rw [diagonal] at negative
  rw [shiftedIntegral_eq_three_mul]
  linarith

end Cartan.Glue
