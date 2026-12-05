import Cartan.Lib.PhysicalSignedTube

namespace Cartan.PhysicalChamberChords

def ControlsChords (dim : ℕ) (center : PhysicalCenter) (lower upper : ℝ) : Prop :=
  ∀ beta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ label ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
  ∀ otherBeta ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ∀ otherLabel ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
  ∀ (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (axis otherAxis : Vec dim),
    ‖axis‖ = 1 → ‖otherAxis‖ = 1 →
    let sourceChord := PhysicalSignedTube.sourceSample 1 axis beta label -
      PhysicalSignedTube.sourceSample rotation otherAxis otherBeta otherLabel
    let imageChord := Folded.meridianPoint axis (physicalPoint center beta label) -
      act rotation 1 (Folded.meridianPoint otherAxis (physicalPoint center otherBeta otherLabel))
    lower * ‖sourceChord‖ ≤ ‖imageChord‖ ∧ ‖imageChord‖ ≤ upper * ‖sourceChord‖

end Cartan.PhysicalChamberChords
