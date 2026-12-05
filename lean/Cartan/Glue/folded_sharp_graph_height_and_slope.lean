import Cartan.Spec.folded_sharp_graph_height_and_slope
import Cartan.Spec.folded_sharp_bracketing_slices
import Cartan.Spec.folded_sharp_core_slab
import Cartan.Spec.folded_sharp_axial_barrier
import Cartan.Spec.folded_sharp_binding_barrier
import Cartan.Spec.folded_sharp_intrinsic_from_height
import Cartan.Spec.folded_sharp_center_slope_transfer

namespace Cartan.Glue

open FoldedSharpStripEstimates

theorem folded_sharp_graph_height_and_slope :
    Cartan.Spec.folded_sharp_bracketing_slices → Cartan.Spec.folded_sharp_core_slab →
    Cartan.Spec.folded_sharp_axial_barrier → Cartan.Spec.folded_sharp_binding_barrier →
    Cartan.Spec.folded_sharp_intrinsic_from_height → Cartan.Spec.folded_sharp_center_slope_transfer →
    Cartan.Spec.folded_sharp_graph_height_and_slope := by
  intro slices slab axial binding intrinsic transfer moving dim dimension param forces tube cylinder
  obtain ⟨cutoff, positive, common⟩ :=
    (slices moving dim dimension tube cylinder).and <|
    (slab moving dim dimension forces tube cylinder).and <|
    (axial moving dim dimension forces tube cylinder).and <|
    (binding moving dim dimension forces tube cylinder).and <|
    (intrinsic moving dim dimension forces tube cylinder).and (transfer moving dim dimension tube cylinder)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared sectionMap small time inTime map height solution gate energy
  obtain ⟨slicesAt, slabAt, axialAt, bindingAt, intrinsicAt, transferAt⟩ := common rows force prepared
  have brackets := slicesAt time inTime map height solution gate energy
  have slabBound := slabAt small time inTime map height solution gate (3526 / 10 ^ 12) (by norm_num) brackets
  have core : HeightOn height (Set.Icc (3 / 8) 11) (364 / 10 ^ 11) := by
    intro logq label radius valid
    exact (slabBound logq label radius valid).trans (by norm_num)
  have leftEdge : HeightOn height {(3 / 8 : ℝ)} (364 / 10 ^ 11) := by
    intro logq label radius valid
    have edge : Real.exp logq = 3 / 8 := radius
    exact core logq label ⟨edge.ge, edge.le.trans (by norm_num)⟩ valid
  have rightEdge : HeightOn height {(11 : ℝ)} (364 / 10 ^ 11) := by
    intro logq label radius valid
    have edge : Real.exp logq = 11 := radius
    exact core logq label ⟨le_trans (by norm_num) edge.ge, edge.le⟩ valid
  have axialBound := axialAt small time inTime map height solution gate (364 / 10 ^ 11) (by norm_num) leftEdge
  have bindingBound := bindingAt small time inTime map height solution gate (364 / 10 ^ 11) (by norm_num) rightEdge
  have globalHeight : ∀ logq label, label ∈ SharpContinuation.labels → |height logq label| ≤ 182 / 10 ^ 10 := by
    intro logq label valid
    by_cases left : Real.exp logq ≤ 3 / 8
    · exact (axialBound logq label left valid).trans (by norm_num [max_def])
    by_cases right : 11 ≤ Real.exp logq
    · exact (bindingBound logq label right valid).trans (by norm_num [max_def])
    exact (core logq label ⟨le_of_not_ge left, le_of_not_ge right⟩ valid).trans (by norm_num)
  have intrinsicBound := intrinsicAt small time inTime map height solution gate globalHeight
  have centerBound := transferAt height solution.smoothHeight gate.1 (825 / 10 ^ 8)
    (by norm_num) (by norm_num) intrinsicBound
  exact ⟨fun logq label valid => (globalHeight logq label valid).trans (by norm_num),
    fun logq label valid => (centerBound logq label valid).trans (by norm_num)⟩

end Cartan.Glue
