import Cartan.Lib.FoldedOrbitLift
import Cartan.Lib.RoundPatchCalculus

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.FoldedBindingDisk

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev Blocks := ℝ × Vec 5 × ℝ

def rotatedMatrix (rotation : Rotation) (first second : ℝ) : Vec 5 :=
  frame.symm (conjugate rotation (frame !₂[first, second, 0, 0, 0]))

def sectionSample (sectionMap : Field (Vec 4)) (beta label : ℝ) (rotation : Rotation) : Blocks :=
  let sample := sectionMap beta label
  (sample 2, rotatedMatrix rotation (sample 0) (sample 1), sample 3)

def Agrees {value : Type*} (disk : Vec 5 → value) (samples : ℝ → ℝ → Rotation → value) : Prop :=
  ∃ radius > (0 : ℝ), ∀ beta ∈ Icc (0 : ℝ) (Real.pi / 2), Real.sin beta < radius →
    ∀ label ∈ Icc (-(Real.pi / 6)) (Real.pi / 6), ∀ rotation : Rotation,
      let source := sourceSection beta label
      disk (rotatedMatrix rotation (source 0) (source 1)) = samples beta label rotation

structure EquatorialJet (disk : Vec 5 → Blocks) : Prop where
  smooth : ContDiffAt ℝ ∞ disk 0
  value : disk 0 = (1, 0, 0)
  derivative : ∀ velocity : Vec 5, fderiv ℝ disk 0 velocity = (0, velocity, 0)

end Cartan.FoldedBindingDisk
