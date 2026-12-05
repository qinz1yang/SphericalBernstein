import Cartan.Spec.folded_slab_zero_ray_conversion
import Cartan.Spec.folded_zero_ray_distance_gradient
import Cartan.Spec.folded_zero_ray_tangent_trace
import Cartan.Spec.folded_zero_ray_angular_area_transport
import Cartan.Spec.folded_zero_ray_contact_flux
import Cartan.Spec.folded_zero_ray_physical_euler
import Cartan.Lib.FoldedHessianPreparedCoefficients

namespace Cartan.Glue

theorem folded_slab_zero_ray_conversion :
    Cartan.Spec.folded_zero_ray_distance_gradient → Cartan.Spec.folded_zero_ray_tangent_trace →
    Cartan.Spec.folded_zero_ray_angular_area_transport → Cartan.Spec.folded_zero_ray_contact_flux →
    Cartan.Spec.folded_zero_ray_physical_euler → Cartan.Spec.folded_slab_zero_ray_conversion := by
  intro gradientAt tangentTrace transport contact physical moving dim dimension param tube cylinder
  have dimBound : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
  have positive : 0 < param := div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  have coefficients := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension
    tube cylinder 1 (by norm_num)
  obtain ⟨cutoff, cutoffPos, common⟩ := coefficients.and (physical moving dim dimension tube)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force ready sectionMap height graph model logq radial label valid rotation
  obtain ⟨sliceFacts, physicalAt⟩ := common rows force ready
  let points := Folded.sectionSlice sectionMap
  have regular : FoldedChamberHessianFiber.Regular points := sliceFacts.2.1
  have inside : Real.exp logq ∈ Set.Ioo (1 / 4) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  have gradientEq := gradientAt param positive sectionMap regular height graph model logq inside label valid rotation
  have traceEq := tangentTrace param positive sectionMap regular height graph model logq inside label valid rotation gradientEq
  have areaEq := transport points param positive regular logq label valid
  have fluxEq := contact points param positive regular logq label valid areaEq
  exact (congrArg abs (traceEq.trans fluxEq)).trans (physicalAt logq label valid)

end Cartan.Glue
