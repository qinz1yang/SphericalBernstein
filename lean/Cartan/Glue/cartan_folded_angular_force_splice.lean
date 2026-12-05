import Cartan.Spec.cartan_folded_angular_force_splice
import Cartan.Spec.cartan_folded_splice_square_profile
import Cartan.Spec.cartan_folded_splice_orbit_forward
import Cartan.Spec.cartan_folded_splice_orbit_inverse
import Cartan.Spec.cartan_folded_splice_center_trace
import Cartan.Spec.cartan_folded_splice_parallel_jacobian
import Cartan.Spec.cartan_folded_splice_equivariant_cutoff

namespace Cartan.Glue

theorem cartan_folded_angular_force_splice : Cartan.Spec.cartan_folded_splice_square_profile →
    Cartan.Spec.cartan_folded_splice_orbit_forward → Cartan.Spec.cartan_folded_splice_orbit_inverse →
    Cartan.Spec.cartan_folded_splice_center_trace → Cartan.Spec.cartan_folded_splice_parallel_jacobian →
    Cartan.Spec.cartan_folded_splice_equivariant_cutoff → Cartan.Spec.cartan_folded_angular_force_splice := by
  intro profile lift invert getTrace getJac splice data dim dimension
  dsimp only
  intro buffered rows caps buffer scale scalePos core signedCore
  let param := 3 / ((dim : ℝ) - 1)
  let sectionMap := Folded.roundSection data rows
  have dimPos : 1 ≤ dim := by omega
  have paramPos : 0 < param := by
    have lower : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith)
  have smoothRows := fun band => (caps band).1
  have radial := profile data param paramPos buffered rows smoothRows buffer
  obtain ⟨forward, smooth, meridian⟩ := lift data param paramPos buffered rows smoothRows buffer radial dim dimPos
  have inverse := invert dim dimPos param paramPos sectionMap buffer forward smooth meridian
  obtain ⟨trace, traces⟩ := getTrace data param paramPos buffered rows smoothRows buffer radial dim dimPos
    forward smooth meridian inverse
  obtain ⟨jac, jacobians⟩ := getJac dim dimPos param paramPos sectionMap buffer forward smooth meridian inverse
  obtain ⟨force, signed, _, formula⟩ := splice dim param scale paramPos scalePos forward smooth inverse
    trace jac traces.1 jacobians.1 jacobians.2.1 core signedCore
  exact ⟨force, signed, FoldedSpliceOrbit.germs_of_interpolation radial meridian traces jacobians formula⟩

end Cartan.Glue
