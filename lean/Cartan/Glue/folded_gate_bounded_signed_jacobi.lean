import Cartan.Spec.folded_gate_bounded_signed_jacobi
import Cartan.Spec.folded_center_hessian_test_gap
import Cartan.Spec.folded_signed_speed_test_closure
import Cartan.Spec.folded_signed_speed_energy_definite
import Cartan.Spec.folded_gate_mixed_area_hessian_change
import Cartan.Spec.folded_gate_mixed_volume_bound
import Cartan.Spec.folded_gate_linearized_trace_testing

namespace Cartan.Glue

open SharpContinuation FoldedEnergyTesting FoldedGateJacobiTesting

theorem folded_gate_bounded_signed_jacobi :
    Spec.folded_center_hessian_test_gap →
    Spec.folded_signed_speed_test_closure →
    Spec.folded_signed_speed_energy_definite →
    Spec.folded_gate_mixed_area_hessian_change →
    Spec.folded_gate_mixed_volume_bound →
    Spec.folded_gate_linearized_trace_testing →
    Spec.folded_gate_bounded_signed_jacobi := by
  intro gapChild closureChild definiteChild areaChild volumeChild testingChild moving dim dimension param tube cylinder
  have gapFine := gapChild moving dim dimension tube cylinder
  have closureFine := closureChild moving dim dimension tube cylinder
  have definiteFine := definiteChild moving dim dimension tube cylinder
  have areaFine := areaChild moving dim dimension tube cylinder
  have volumeFine := volumeChild moving dim dimension tube cylinder
  have testingFine := testingChild moving dim dimension tube cylinder
  obtain ⟨cutoff, positive, claims⟩ := gapFine.and (closureFine.and
    (definiteFine.and (areaFine.and (volumeFine.and testingFine))))
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  obtain ⟨gap, closure, definite, area, volume, testing⟩ := claims rows force ready
  let sectionMap := Folded.roundSection moving rows
  change HessianBounds param sectionMap → SmallVolumeDerivative dim sectionMap force →
    FoldedGateImages.KernelOnGate dim sectionMap force
  intro hessian small time map height solution heightJet speed smooth continuous odd bounded kernel
  obtain ⟨bound, speedJet⟩ := bounded
  obtain ⟨scale, scalePos, normalized⟩ := exists_closedJet_smul speedJet
  let scaled := scale • speed
  have scaledSmooth : ChamberSmooth scaled := ContDiffOn.const_smul scale smooth
  have scaledCont : ContinuousOn (Function.uncurry scaled) (Set.prod Set.univ labels) :=
    continuous.const_smul scale
  have scaledOdd (logq label : ℝ) (inside : label ∈ labels) : scaled logq (-label) = -scaled logq label := by
    change scale * speed logq (-label) = -(scale * speed logq label)
    rw [odd logq label inside, mul_neg]
  have dense := closure scaled scaledSmooth scaledCont scaledOdd normalized
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis, EuclideanSpace.norm_single]
  have weak := testing time map height solution heightJet scaled scaledSmooth axis unit
    (fun beta label inside => zero_rate_smul
      (residual := traceResidual dim sectionMap force time axis beta label) scale (kernel beta label inside axis unit))
  let size := energyNorm param sectionMap scaled
  let areaLoss : ℝ := 791 / 2 ^ 23 + 351 / 120000
  let volumeLoss : ℝ := 1 / 65536
  have sizeNonneg : 0 ≤ size := Real.sqrt_nonneg _
  have costNonneg : 0 ≤ (areaLoss + volumeLoss) * size := by
    dsimp only [areaLoss, volumeLoss]
    positivity
  have estimate : (255 / 65536 : ℝ) * size ≤ (areaLoss + volumeLoss) * size := by
    apply gap hessian scaled scaledSmooth normalized dense _ costNonneg
    intro test unitTest
    let endpoint := areaPairing param sectionMap height scaled test
    let center := centerPairing param sectionMap scaled test
    let swept := volumePairing dim sectionMap force axis height scaled test
    have changeBound : |endpoint - center| ≤ areaLoss * size :=
      area hessian height scaled solution.smoothHeight heightJet scaledSmooth normalized dense test unitTest
    have sweptBound : |swept| ≤ volumeLoss * size :=
      volume small axis unit height scaled solution.smoothHeight heightJet scaledSmooth normalized test unitTest
    have endpointBound : |endpoint| ≤ volumeLoss * size := calc
      |endpoint| = |(1 - (time : ℝ)) * swept| := weak test
      _ = (1 - (time : ℝ)) * |swept| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr time.2.2)]
      _ ≤ |swept| := mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 time.2.1)
      _ ≤ _ := sweptBound
    change |center| ≤ _
    calc
      |center| = |endpoint - (endpoint - center)| := by rw [sub_sub_cancel]
      _ ≤ |endpoint| + |endpoint - center| := abs_sub _ _
      _ ≤ volumeLoss * size + areaLoss * size := add_le_add endpointBound changeBound
      _ = _ := by ring
  have zeroSize : size = 0 := by
    dsimp only [areaLoss, volumeLoss] at estimate
    linarith only [estimate, sizeNonneg]
  have zeroScaled := definite scaled scaledSmooth scaledCont scaledOdd normalized zeroSize
  intro logq label inside
  exact (mul_eq_zero.mp (show scale * speed logq label = 0 from zeroScaled logq label inside)).resolve_left scalePos.ne'

end Cartan.Glue
