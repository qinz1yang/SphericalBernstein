import Cartan.Lib.FoldedSmoothCenters

noncomputable section

open Set

namespace Cartan.FoldedOrbitLift

def matrixPart {dim : ℕ} (point : Sphere (dim + 4)) : traceFree :=
  frame ((split dim 5) point.val).snd

def IsMeridianLift {dim : ℕ} (physical : Field (Vec 4))
    (lift : Sphere (dim + 4) → Sphere (dim + 5)) : Prop :=
  ∀ point target, lift point = target ↔
    ∃ beta ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6),
    ∃ axis : Vec dim, ‖axis‖ = 1 ∧ ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ((split dim 5) point.val).fst = Real.cos beta • axis ∧
      matrixPart point = conjugate rotation (frame !₂[(sourceSection beta label) 0,
        (sourceSection beta label) 1, 0, 0, 0]) ∧
      target.val = act rotation 1 (Folded.meridianPoint axis (physical beta label))

end Cartan.FoldedOrbitLift
