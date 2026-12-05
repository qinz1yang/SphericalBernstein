import Cartan.Lib.PhysicalTubeTransfer

namespace Cartan.PhysicalOrderedChordSupport

def ShortChordSupport (dim : ℕ) (center : Cartan.PhysicalCenter) : Prop :=
  ∀ beta, beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
    ∀ label, label ∈ Set.Icc (0 : ℝ) (Real.pi / 6) →
    ∀ otherBeta, otherBeta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
    ∀ otherLabel, otherLabel ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) →
      let anchor := Cartan.physicalFrame center beta label
      let chord := (Cartan.physicalFrame center otherBeta otherLabel).1 - anchor.1
      let acceleration : ℝ := if dim = 4 then 15 else 17
      (‖Cartan.sourceSection beta label - Cartan.sourceSection otherBeta otherLabel‖ <
          2 / (7 * acceleration) ∨
        (∀ radial, radial ∈ Set.uIcc beta otherBeta →
          ∀ angular, angular ∈ Set.uIcc label otherLabel →
            ‖(Cartan.physicalFrame center radial angular).1 - anchor.1‖ <
              2 / acceleration)) →
      chord ≠ 0 →
      2 * |inner ℝ anchor.2 chord| < 49 * ‖chord‖ ^ 2

def PositiveAnchorSupport (center : Cartan.PhysicalCenter) : Prop :=
  ∀ beta, beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
    ∀ label, label ∈ Set.Icc (0 : ℝ) (Real.pi / 6) →
    ∀ otherBeta, otherBeta ∈ Set.Icc (0 : ℝ) (Real.pi / 2) →
    ∀ otherLabel, otherLabel ∈ Set.Icc (-(Real.pi / 6)) (Real.pi / 6) →
      let anchor := Cartan.physicalFrame center beta label
      let chord := (Cartan.physicalFrame center otherBeta otherLabel).1 - anchor.1
      chord ≠ 0 →
      2 * |inner ℝ anchor.2 chord| < 49 * ‖chord‖ ^ 2

end Cartan.PhysicalOrderedChordSupport
