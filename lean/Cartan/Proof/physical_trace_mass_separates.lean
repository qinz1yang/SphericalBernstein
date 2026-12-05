import Cartan.Spec.physical_trace_mass_separates
import Cartan.Lib.PhysicalContinuousTraceChamber
import Cartan.Lib.PhysicalSignedTestExtension
import Cartan.Lib.PhysicalAreaVariationData
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.Proof

open PhysicalChamberForms PhysicalDistanceHomotopy PhysicalDistanceSchauder
open PhysicalTrialQuadrature PhysicalSignedMassPairing PhysicalContinuousTraceChamber

theorem physical_trace_mass_separates : Cartan.Spec.physical_trace_mass_separates := by
  intro dim center normal dimension tube bounds field regular signed annihilates
  have dim_ge : 2 ≤ dim := by omega
  let _ : NeZero dim := ⟨by omega⟩
  let trace := Function.uncurry (sectionHeight dim center field)
  let weighted := fun point : ℝ × ℝ => (geometry dim center point.1 point.2).density * trace point
  have closedRegular : ContinuousOn trace closedChamber := section_continuousOn_closed tube regular
  have weightedRegular : ContinuousOn weighted chamber := bounds.regular.1.mul
    (closedRegular.mono chamber_subset_closed)
  have chamberOpen : IsOpen chamber := isOpen_Ioo.prod isOpen_Ioo
  have almost : ∀ᵐ point ∂(volume : Measure (ℝ × ℝ)), point ∈ chamber → weighted point = 0 := by
    apply chamberOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (weightedRegular.locallyIntegrableOn chamber_measurable)
    intro probe smooth compact support
    let test : tests := ⟨probe, Submodule.subset_span (by exact ⟨smooth, compact, support⟩)⟩
    obtain ⟨lifted, agrees⟩ := PhysicalSignedTestExtension.lift_test tube test
    have pairing := annihilates lifted
    unfold PhysicalDistanceSchauder.massPair at pairing
    have zeroIntegral := (mul_eq_zero.mp pairing).resolve_left (calibration_pos dim).ne'
    have productRegular : ContinuousOn (fun point => trace point * probe point) closedChamber :=
      closedRegular.mul smooth.continuous.continuousOn
    obtain ⟨bound, bounded⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn productRegular
    have finite : Integrable (fun point => weighted point * probe point) rectangle := by
      simpa only [weighted, mul_assoc] using integrable_weighted_of_bounded dim_ge bounds
        (productRegular.mono chamber_subset_closed) (bound := bound) (fun point hp => bounded point (chamber_subset_closed hp))
    calc
      ∫ point, probe point • weighted point = ∫ point in chamber, probe point • weighted point := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point outside
        rw [image_eq_zero_of_notMem_tsupport (fun member => outside (support member)), zero_smul]
      _ = PhysicalTrialQuadrature.integral (fun point => weighted point * probe point) := by
        rw [PhysicalTrialQuadrature.integral, rectangle_eq]
        exact setIntegral_congr_fun chamber_measurable fun point _ => mul_comm _ _
      _ = chamberIntegral (fun beta label => weighted (beta, label) * probe (beta, label)) := integral_eq finite
      _ = chamberIntegral (fun beta label => weighted (beta, label) * sectionHeight dim center lifted.val beta label) := by
        apply PhysicalAreaVariationData.chamberIntegral_congr
        intro beta label member
        exact congrArg (weighted (beta, label) * ·) (agrees (x := (beta, label)) member).symm
      _ = 0 := zeroIntegral
  have interiorWeighted : EqOn weighted (fun _ => 0) chamber :=
    (volume : Measure (ℝ × ℝ)).eqOn_open_of_ae_eq ((ae_restrict_iff' chamber_measurable).2 almost)
      chamberOpen weightedRegular continuousOn_const
  have interiorZero : EqOn trace 0 chamber := by
    intro point member
    exact (mul_eq_zero.mp (interiorWeighted member)).resolve_left
      (PhysicalAreaSpatialRegularity.density_pos bounds ⟨point, member⟩).ne'
  exact eqOn_zero_of_closed_chamber tube signed (interiorZero.of_subset_closure closedRegular
    continuousOn_const chamber_subset_closed PhysicalGraphHeight.chamber_closure.ge)

end Cartan.Proof
