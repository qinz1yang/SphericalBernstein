import Cartan.Spec.folded_sharp_parallel_trace_bounds
import Cartan.Spec.folded_sharp_presented_distance_tensors
import Cartan.Spec.folded_sharp_ray_center_extension
import Cartan.Spec.folded_sharp_ray_center_force_bounds
import Cartan.Spec.folded_sharp_regular_tube_level_extension
import Cartan.Spec.folded_sharp_regular_tube_level_bounds
import Cartan.Spec.folded_sharp_signed_ray_trace_increment

namespace Cartan.Glue

theorem folded_sharp_parallel_trace_bounds :
    Cartan.Spec.folded_sharp_presented_distance_tensors →
    Cartan.Spec.folded_sharp_ray_center_extension →
    Cartan.Spec.folded_sharp_ray_center_force_bounds →
    Cartan.Spec.folded_sharp_regular_tube_level_extension →
    Cartan.Spec.folded_sharp_regular_tube_level_bounds →
    Cartan.Spec.folded_sharp_signed_ray_trace_increment →
    Cartan.Spec.folded_sharp_parallel_trace_bounds := by
  intro distance center centerBounds level levelBounds increment moving dim dimension param compact tube cylinder
  obtain ⟨cutoff, cutoffPos, common⟩ :=
    (distance moving dim dimension tube cylinder).and <|
    (center moving dim dimension tube cylinder).and <|
    (centerBounds moving dim dimension compact tube cylinder).and <|
    (level moving dim dimension tube cylinder).and <|
    (levelBounds moving dim dimension tube cylinder).and (increment moving dim dimension tube cylinder)
  refine ⟨cutoff, cutoffPos, ?_⟩
  intro rows force prepared sectionMap height graph model
  obtain ⟨distAt, centerAt, forceAt, levelAt, boundAt, incrementAt⟩ := common rows force prepared
  obtain ⟨centerTrace, centerReg, centerRay⟩ := centerAt height graph model
  obtain ⟨quotient, quotientReg, quotientRay⟩ := levelAt height graph model
  refine ⟨centerTrace, quotient, centerReg, quotientReg, centerRay, ?_, ?_⟩
  · intro point member unit
    obtain ⟨speed, hess, third⟩ := distAt height graph model point member unit
    obtain ⟨value, slope⟩ := boundAt height graph model quotient quotientReg quotientRay point member unit
    exact ⟨speed, hess, third, value, slope, forceAt height graph model centerTrace centerReg centerRay point member unit⟩
  · rintro ⟨time, angular⟩ member unit nonzero
    obtain ⟨logq, label, amplitude, rotation, valid, small, timeEq, rayEq⟩ :=
      model.covers (time, angular) member unit nonzero
    change angular = FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label amplitude at rayEq
    subst angular
    rw [centerRay logq label valid amplitude small rotation time timeEq,
      (model.on_ray logq label valid amplitude small rotation time timeEq).2.2.1]
    exact incrementAt height graph model quotient quotientReg quotientRay logq label valid amplitude small rotation time timeEq

end Cartan.Glue
