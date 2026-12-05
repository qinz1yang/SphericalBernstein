import Cartan.Spec.folded_endpoint_chamber_negative_deformation
import Cartan.Spec.cartan_folded_smoothed_slice_buffer
import Cartan.Spec.folded_chamber_test_hessian_persistence
import Cartan.Spec.folded_signed_test_graph_realization
import Cartan.Spec.folded_graph_hausdorff_area_increment
import Cartan.Spec.folded_contact_line_density_regular
import Cartan.Spec.folded_contact_increment_second_derivative
import Cartan.Lib.RoundEmbeddedSurface
import Cartan.Lib.CompactRegularPatchArea

open Set Filter Topology

namespace Cartan.Glue

open Folded FoldedCenterPreparation SharpContinuation FoldedChamberAreaPath

theorem folded_endpoint_chamber_negative_deformation :
    Cartan.Spec.cartan_folded_smoothed_slice_buffer →
    Cartan.Spec.folded_chamber_test_hessian_persistence →
    Cartan.Spec.folded_signed_test_graph_realization →
    Cartan.Spec.folded_graph_hausdorff_area_increment →
    Cartan.Spec.folded_contact_line_density_regular →
    Cartan.Spec.folded_contact_increment_second_derivative →
    Cartan.Spec.folded_endpoint_chamber_negative_deformation := by
  intro bufferAt negative realize areaAt regular differentiate moving dim dimBound
  dsimp only
  intro tube
  obtain ⟨cutoff, cutoffPos, bufferRows⟩ := bufferAt moving dim dimBound tube
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force prepared
  intro hessian map height solution gate
  let param := parameter dim
  let sectionMap := roundSection moving rows
  let surface := graphRange dim sectionMap height
  have cap : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(prepared.1 band).1, (prepared.1 band).2.1⟩
  have buffer := bufferRows rows cap (fun band => (prepared.1 band).2.2)
  obtain ⟨test, testNeg⟩ := negative param sectionMap height hessian solution.smoothHeight gate
  obtain ⟨family, signed, images⟩ := realize moving dim dimBound tube rows cap buffer height
    solution.continuousHeight solution.smoothHeight solution.odd gate.1 test
  letI : Nonempty (Sphere (dim + 4)) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have closed := RoundVar.closedSurface_of_embedding (dim + 4) (Sphere (dim + 4)) map solution.embedding
  have finite : area surface < ⊤ := by
    change area (graphRange dim sectionMap height) < ⊤
    rw [← solution.image]
    simpa only [area, Nat.cast_add, Nat.cast_ofNat] using
      CompactRegularPatchArea.finite_area closed.2.1 closed.2.2
  obtain ⟨factor, factorPos, formula⟩ := areaAt dim dimBound
  have graphAreas := formula moving tube rows cap buffer height solution.continuousHeight
    solution.smoothHeight solution.odd gate.1 finite test
  have differentiable := differentiate param sectionMap height test
    (regular moving dim dimBound tube rows cap buffer height solution.smoothHeight
      (fun logq label inside => gate.1 logq label ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩) test)
  have areas : (fun amp => (area (Polar.variedSurface surface family amp)).toReal) =ᶠ[𝓝 (0 : ℝ)]
      fun amp => (area surface).toReal + factor * contactIncrement param sectionMap height test amp :=
    (images.fun_comp (fun target => (area target).toReal)).trans graphAreas
  rw [solution.image]
  refine ⟨family, signed, factor * areaHessian param sectionMap height test,
    mul_neg_of_pos_of_neg factorPos testNeg, ?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ areas.deriv
  simpa only [deriv_const_add', deriv_const_mul_field'] using differentiable.const_mul factor

end Cartan.Glue
