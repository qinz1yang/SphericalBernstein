import Cartan.Lib.FoldedBufferedTube
import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.FoldedMeridianControl

noncomputable section

namespace Cartan.FoldedSquareTube

open Set Folded FoldedCenterPreparation

abbrev labels := Icc (-(Real.pi / 6)) (Real.pi / 6)

abbrev heights := Icc (-(1 / 2 ^ 18 : ℝ)) (1 / 2 ^ 18)

abbrev rectangle := labels ×ˢ heights

abbrev fittedPoints (data : MovingData) (param : ℝ) :=
  sliceAtSquare (roundSection data (fittedRows data param))

def sourceGap (label : ℝ) := sliceGap !₂[Real.cos label, Real.sin label, 0]

abbrev strip (points : Field (Vec 3)) (square : ℝ) (pair : ℝ × ℝ) :=
  parallelSlice points square pair.1 pair.2

def RadialDescent (sectionMap : Field (Vec 4)) : Prop :=
  ∀ label ∈ labels,
    let axial := fun radial => sectionMap (Real.arcsin (Real.sqrt radial)) label 2
    axial 0 = 1 ∧ axial 1 = 0 ∧ (∀ radial ∈ Ioo (0 : ℝ) 1, 0 < axial radial) ∧
      ∀ radial ∈ Icc (0 : ℝ) 1, derivWithin (fun arg => (axial arg) ^ 2) (Icc 0 1) radial < 0

structure FittedChart (data : MovingData) (param : ℝ) : Prop where
  atLog : ∀ logq : ℝ, fittedPoints data param (Real.exp (2 * logq) / (1 + Real.exp (2 * logq))) =
    angularSlice data param logq
  signed : ∀ square ∈ Ico (0 : ℝ) 1, FoldedMeridian.SignedSection (fittedPoints data param square)
  immersed : ∀ square ∈ Ico (0 : ℝ) 1, ∀ label ∈ labels, deriv (fittedPoints data param square) label ≠ 0
  wall : ∀ square ∈ Ico (0 : ℝ) 1, ∀ label ∈ labels, ∀ index : Fin 3, sourceGap label index = 0 →
    sliceGap (fittedPoints data param square label) index = 0
  axial : ∀ pair ∈ rectangle,
    ContinuousWithinAt (fun square => strip (fittedPoints data param) square pair) (Ici 0) 0

def ChordLower (points : Field (Vec 3)) (lower : ℝ) : Prop :=
  ∀ square ∈ Ico (0 : ℝ) 1, ∀ first ∈ rectangle, ∀ second ∈ rectangle,
    lower * dist first second ≤ dist (strip points square first) (strip points square second)

def GapLower (points : Field (Vec 3)) (lower : ℝ) : Prop :=
  ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle, ∀ index : Fin 3,
    lower * sourceGap pair.1 index ≤ sliceGap (strip points square pair) index

structure StripPerturbation (reference points : Field (Vec 3)) (tolerance : ℝ) : Prop where
  value : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle,
    ‖strip points square pair - strip reference square pair‖ ≤ tolerance
  increments : ∀ square ∈ Ico (0 : ℝ) 1, ∀ first ∈ rectangle, ∀ second ∈ rectangle,
    dist (strip points square first - strip reference square first)
      (strip points square second - strip reference square second) ≤ tolerance * dist first second
  differentiable : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle,
    DifferentiableAt ℝ (fun angle => parallelSlice points square angle pair.2) pair.1
  wall : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle, ∀ index : Fin 3, sourceGap pair.1 index = 0 →
    sliceGap (strip points square pair) index = sliceGap (strip reference square pair) index

end Cartan.FoldedSquareTube
