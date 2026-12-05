import Cartan.Spec.folded_slab_invariant_height_lift
import Cartan.Spec.folded_slab_closed_jet_meridian_lipschitz
import Cartan.Spec.folded_slab_lipschitz_matrix_descent
import Cartan.Spec.folded_slab_conic_ray_incidence
import Cartan.Spec.embedded_sphere_cone_regular_equations
import Cartan.Spec.folded_slab_axial_equation_pullback
import Cartan.Spec.lipschitz_graph_smooth_of_regular_equations

namespace Cartan.Glue

theorem folded_slab_invariant_height_lift :
    Cartan.Spec.folded_slab_closed_jet_meridian_lipschitz →
    Cartan.Spec.folded_slab_lipschitz_matrix_descent →
    Cartan.Spec.folded_slab_conic_ray_incidence →
    Cartan.Spec.embedded_sphere_cone_regular_equations →
    Cartan.Spec.folded_slab_axial_equation_pullback →
    Cartan.Spec.lipschitz_graph_smooth_of_regular_equations →
    Cartan.Spec.folded_slab_invariant_height_lift := by
  intro meridian descend incidence cone pullback smooth moving dim lower param tube _ rows cap
    sectionMap buffer chart force time _ map height solution gate
  have positive : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    have bound : (8 : ℝ) ≤ dim := by exact_mod_cast lower
    exact div_pos (by norm_num) (by linarith)
  have labelBound := meridian moving param positive tube rows (fun band => (cap band).1) buffer
    height solution.continuousHeight solution.smoothHeight solution.odd gate
  obtain ⟨field, lipschitz, represents, samples⟩ := descend height labelBound
  have onCone := incidence moving dim positive tube rows buffer chart.forward chart.ray_values
    height field gate.1 represents
  rw [← solution.image] at onCone
  have equations := pullback dim (by omega) param sectionMap chart field _
    (cone (dim + 4) map solution.embedding) onCone
  have openBase : IsOpen FoldedSlabRayCoordinates.base :=
    (isOpen_Ioo.preimage (Real.continuous_exp.comp continuous_fst)).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  exact ⟨field, smooth _ field openBase lipschitz equations, samples⟩

end Cartan.Glue
