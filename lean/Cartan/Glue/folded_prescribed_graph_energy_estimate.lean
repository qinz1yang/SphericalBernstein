import Cartan.Spec.folded_prescribed_graph_energy_estimate
import Cartan.Spec.folded_prescribed_graph_energy_volume_derivative
import Cartan.Spec.folded_center_first_variation_test_bound
import Cartan.Spec.folded_gate_height_test_closure
import Cartan.Spec.folded_center_hessian_test_gap
import Cartan.Spec.folded_area_segment_test_remainder
import Cartan.Spec.folded_prescription_weak_test_residual

namespace Cartan.Glue

open FoldedEnergyTesting SharpContinuation

theorem folded_prescribed_graph_energy_estimate :
    Spec.folded_prescribed_graph_energy_volume_derivative →
    Spec.folded_center_first_variation_test_bound →
    Spec.folded_gate_height_test_closure →
    Spec.folded_center_hessian_test_gap →
    Spec.folded_area_segment_test_remainder →
    Spec.folded_prescription_weak_test_residual →
    Spec.folded_prescribed_graph_energy_estimate := by
  intro volumeChild loadChild closureChild gapChild areaChild weakChild
  intro moving dim dimBound param forceBounds tube cylinder
  have volumeFine := volumeChild moving dim dimBound tube
  have loadFine := loadChild moving dim dimBound forceBounds tube cylinder
  have closureFine := closureChild moving dim dimBound tube cylinder
  have gapFine := gapChild moving dim dimBound tube cylinder
  have areaFine := areaChild moving dim dimBound tube cylinder
  have weakFine := weakChild moving dim dimBound tube cylinder
  obtain ⟨cutoff, positive, claims⟩ := volumeFine.and (loadFine.and
    (closureFine.and (gapFine.and (areaFine.and weakFine))))
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  obtain ⟨volume, load, closure, gap, area, weak⟩ := claims rows force ready
  refine ⟨volume, ?_⟩
  intro hessian time timeGate map height solution jet
  obtain ⟨energyNonneg, dense⟩ := closure time timeGate map height solution jet
  let sectionMap := Folded.roundSection moving rows
  let size := energyNorm param sectionMap height
  let loadBound : ℝ := 1 / 2 ^ 52
  let areaLoss : ℝ := (791 / 2 ^ 23 + 351 / 120000) / 2
  let volumeLoss : ℝ := 1 / 65536
  have sizeNonneg : 0 ≤ size := Real.sqrt_nonneg _
  have boundNonneg : 0 ≤ loadBound + (areaLoss + volumeLoss) * size := by
    dsimp only [loadBound, areaLoss, volumeLoss]
    positivity
  have estimate : (255 / 65536 : ℝ) * size ≤ loadBound + (areaLoss + volumeLoss) * size := by
    apply gap hessian height solution.smoothHeight jet dense _ boundNonneg
    intro test unitTest
    let base := firstVariation param sectionMap 0 test
    let endpoint := firstVariation param sectionMap height test
    let mixed := centerPairing param sectionMap height test
    have baseSmall : |base| ≤ loadBound := load test unitTest
    have timeSmall : |time * base| ≤ loadBound := calc
      |time * base| = time * |base| := by rw [abs_mul, abs_of_nonneg timeGate.1]
      _ ≤ |base| := mul_le_of_le_one_left (abs_nonneg _) timeGate.2
      _ ≤ loadBound := baseSmall
    have areaSmall : |endpoint - base - mixed| ≤ areaLoss * size :=
      area hessian height solution.smoothHeight jet dense test unitTest
    have weakSmall : |endpoint - (1 - time) * base| ≤ volumeLoss * size :=
      weak volume time timeGate map height solution jet test unitTest
    obtain ⟨timeLower, timeUpper⟩ := abs_le.mp timeSmall
    obtain ⟨areaLower, areaUpper⟩ := abs_le.mp areaSmall
    obtain ⟨weakLower, weakUpper⟩ := abs_le.mp weakSmall
    change |mixed| ≤ _
    apply abs_le.mpr
    constructor <;> linarith only [timeLower, timeUpper, areaLower, areaUpper, weakLower, weakUpper]
  have normBound : size ≤ 94 / 10 ^ 15 := by
    dsimp only [loadBound, areaLoss, volumeLoss] at estimate
    linarith only [estimate]
  have square : size ^ 2 = energySq param sectionMap height := Real.sq_sqrt energyNonneg
  change energySq param sectionMap height ≤ _
  rw [← square]
  exact pow_le_pow_left₀ sizeNonneg normBound 2

end Cartan.Glue
