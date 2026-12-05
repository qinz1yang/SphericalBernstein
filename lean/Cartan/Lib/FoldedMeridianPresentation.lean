import Cartan.Lib.FoldedOrbitLift

namespace Cartan.FoldedMeridianPresentation

abbrev Presents {dim : ℕ} (point : Sphere (dim + 4)) (beta label : ℝ) (axis : Vec dim)
    (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Prop :=
  ((split dim 5) point.val).fst = Real.cos beta • axis ∧
    FoldedOrbitLift.matrixPart point = conjugate rotation (frame !₂[(sourceSection beta label) 0,
      (sourceSection beta label) 1, 0, 0, 0])

noncomputable abbrev image {dim : ℕ} (physical : Field (Vec 4)) (beta label : ℝ)
    (axis : Vec dim) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Vec (dim + 6) :=
  act rotation 1 (Folded.meridianPoint axis (physical beta label))

end Cartan.FoldedMeridianPresentation
