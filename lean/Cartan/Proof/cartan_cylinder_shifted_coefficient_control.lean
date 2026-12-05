import Cartan.Spec.cartan_cylinder_shifted_coefficient_control
import Cartan.Lib.CylinderFoldedFrameJets

open Set

namespace Cartan.Proof

theorem cartan_cylinder_shifted_coefficient_control : Cartan.Spec.cartan_cylinder_shifted_coefficient_control := by
  intro moving _ chart low high window param member certified
  obtain ⟨nonneg, geo⟩ := CylinderBranchJetBounds.spectral_parameter window member
  obtain ⟨inverse, branch⟩ := certified
  have continuity (shift : ℝ) (velocity : Coords 2) (value : ℝ) : ContinuousOn
      (fun point : ℝ × ℝ => (shiftedForm moving param shift point.1 point.2).eval velocity value)
      ((univ : Set ℝ) ×ˢ Ioo 0 (Real.pi/6)) := by
    intro point inside
    exact (CylinderOpenSliceJets.fixedJet_continuousAt nonneg branch inside.2
      (CylinderFoldedFrameJets.angularSlice_regular moving chart geo inverse branch inside.2)
      shift velocity value).continuousWithinAt
  exact ⟨⟨continuity _, 36864, by norm_num, fun _ _ hz => CylinderBranchJetBounds.minus_bound nonneg branch hz⟩,
    ⟨continuity _, 38400, by norm_num, fun _ _ hz => CylinderBranchJetBounds.plus_bound nonneg branch hz⟩⟩

end Cartan.Proof
