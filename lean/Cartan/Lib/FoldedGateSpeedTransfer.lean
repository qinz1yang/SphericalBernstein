import Cartan.Lib.FoldedGateNormalChart
import Cartan.Lib.FoldedLogMeridianModel

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedGateSpeedTransfer

open SharpContinuation

def Represents (dim : ℕ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (normal : Vec (dim + 6) → Vec (dim + 6)) (speed : Vec (dim + 6) → ℝ)
    (angular : Field ℝ) : Prop :=
  ∀ logq label, label ∈ labels → ∀ axis : Vec dim, ‖axis‖ = 1 →
    let ray := fun angle : ℝ => Folded.meridianPoint axis
      (FoldedLogMeridianModel.model (parameter dim) sectionMap (fun _ _ => angle) logq label)
    let point := Folded.meridianPoint axis
      (FoldedLogMeridianModel.model (parameter dim) sectionMap height logq label)
    speed point = angular logq label * ⟪deriv ray (height logq label), normal point⟫_ℝ

def JetBoundOn (param : ℝ) (sectionMap : Field (Vec 4)) (angular : Field ℝ)
    (region : Set ℝ) (bound : ℝ) : Prop :=
  (∀ logq ∈ region, ∀ label ∈ labels, |angular logq label| ≤ bound) ∧
    ∀ logq ∈ region, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      √(slopeSq param sectionMap angular logq label) ≤ bound

theorem jetBound_of_halves {param axialBound bindingBound : ℝ} {sectionMap : Field (Vec 4)}
    {angular : Field ℝ} (axial : JetBoundOn param sectionMap angular (Iic 0) axialBound)
    (binding : JetBoundOn param sectionMap angular (Ici 0) bindingBound) :
    JetBound param sectionMap angular (max axialBound bindingBound) (max axialBound bindingBound) := by
  constructor
  · intro logq label member
    rcases le_total logq 0 with left | right
    · exact (axial.1 logq left label member).trans (le_max_left ..)
    · exact (binding.1 logq right label member).trans (le_max_right ..)
  · intro logq label member
    rcases le_total logq 0 with left | right
    · exact (axial.2 logq left label member).trans (le_max_left ..)
    · exact (binding.2 logq right label member).trans (le_max_right ..)

end Cartan.FoldedGateSpeedTransfer
