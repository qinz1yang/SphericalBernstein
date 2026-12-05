import Cartan.Lib.FoldedGatedEnergyIntegrability
import Cartan.Spec.folded_prescription_weak_test_residual

noncomputable section

open Set MeasureTheory

namespace Cartan.FoldedPrescribedEnergyTests

open Folded SharpContinuation FoldedCenterPreparation FoldedEnergyTesting
open FoldedPrescribedVolumePairing FoldedGatedEnergyIntegrability

theorem fine_sectionBuffer (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) :
    FineCenters moving dim (fun rows _ => SectionBuffer (roundSection moving rows)) := by
  obtain ⟨accuracy, positive, stable⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim dimension tube
  exact ⟨accuracy, positive, fun rows _ ready => stable rows
    (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)⟩

theorem fine_solution_energy (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) (cylinder : CylinderBounds moving (parameter dim)) :
    FineCenters moving dim (fun rows force => let sectionMap := roundSection moving rows
      SmallVolumeDerivative dim sectionMap force ∧ OnClosedGate dim sectionMap force (fun height =>
        0 ≤ energySq (parameter dim) sectionMap height ∧ Integrable (energyDensity (parameter dim) sectionMap height) stripMeasure ∧
          ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ test : chamberTests, UnitTest (parameter dim) sectionMap test →
          |∫ site, prescribedPairing sectionMap force axis height (testField test) site ∂stripMeasure| ≤
            (1 / 65536) * energyNorm (parameter dim) sectionMap height)) := by
  obtain ⟨accuracy, positive, stable⟩ := (fine_sectionBuffer moving dim dimension tube).and
    (FoldedFinePrescribedVolume.fine_smallVolumeDerivative moving dim dimension tube)
  refine ⟨accuracy, positive, ?_⟩
  intro rows force ready
  obtain ⟨buffer, small⟩ := stable rows force ready
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have paramPos : 0 < parameter dim := div_pos (by norm_num) (by linarith)
  refine ⟨small, ?_⟩
  intro time timeGate map height solution jet
  have caps : SmoothCapRows (fittedRows moving (parameter dim)) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  exact ⟨FoldedBufferedEnergyMass.energySq_nonneg buffer paramPos.le height,
    gated_integrable paramPos tube cylinder caps buffer solution.smoothHeight jet,
    fun _ unit _ unitTest => prescribed_unit_test ready paramPos tube cylinder buffer small unit solution.smoothHeight jet unitTest⟩

def WeakTraceIdentity (dim : ℕ) (sectionMap : Field (Vec 4)) (force : Vec (dim + 6) → ℝ) : Prop :=
  ∀ time ∈ Icc (0 : ℝ) 1, ∀ map height, Solution dim sectionMap force time map height →
    ClosedJet (parameter dim) sectionMap height → ∀ test : chamberTests, ∃ axis : Vec dim, ‖axis‖ = 1 ∧
      |firstVariation (parameter dim) sectionMap height test - (1 - time) * firstVariation (parameter dim) sectionMap 0 test| =
        (1 - time) * |∫ site, prescribedPairing sectionMap force axis height (testField test) site ∂stripMeasure|

theorem weak_residual_of_trace_identity
    (identity : ∀ (moving : MovingData) (dim : ℕ), 8 ≤ dim → BufferedTube moving (parameter dim) →
      CylinderBounds moving (parameter dim) → FineCenters moving dim (fun rows force =>
        WeakTraceIdentity dim (roundSection moving rows) force)) : Spec.folded_prescription_weak_test_residual := by
  intro moving dim dimension param tube cylinder
  obtain ⟨accuracy, positive, stable⟩ := (fine_solution_energy moving dim dimension tube cylinder).and
    (identity moving dim dimension tube cylinder)
  refine ⟨accuracy, positive, ?_⟩
  intro rows force ready sectionMap small time interval map height solution jet test unitTest
  obtain ⟨⟨_, energy⟩, equation⟩ := stable rows force ready
  obtain ⟨axis, unit, pairingEq⟩ := equation time interval map height solution jet test
  rw [pairingEq]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ interval.1)).trans
    ((energy time interval map height solution jet).2.2 axis unit test unitTest)

end Cartan.FoldedPrescribedEnergyTests
