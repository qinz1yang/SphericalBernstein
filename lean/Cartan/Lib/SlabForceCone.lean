import Cartan.Lib.FoldedMeridianUndilation

noncomputable section

open scoped InnerProductSpace

namespace Cartan.SlabForceCone

def stretchedGram (param : ℝ) (frame : Fin 3 → Vec 4) : SqMat 3 :=
  Matrix.of fun row col => ⟪frame row, frame col⟫_ℝ +
    (param⁻¹ - 1) * frame row 2 * frame col 2

def meridian (param : ℝ) (points : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let frame := Fin.cons (points beta label) (fun axis : Fin 2 => derivAxis axis points beta label)
  let inverse := (stretchedGram param frame)⁻¹
  let normal := compactNormal points beta label
  ∑ first : Fin 2, ∑ second : Fin 2, inverse first.succ second.succ *
    ⟪derivAxis first (derivAxis second points) beta label, normal⟫_ℝ

def orbit (points : Field (Vec 4)) (beta label : ℝ) : ℝ :=
  let point := points beta label
  let normal := compactNormal points beta label
  (-(∑ index : Fin 3, gap normal.ofLp index / gap point.ofLp index) - 3 * normal 2 / point 2)

def rayLength (param : ℝ) (point : Vec 4) : ℝ :=
  ‖FoldedMeridianUndilation.stretch (Real.sqrt param)⁻¹ point‖

def normalLength (param : ℝ) (normal : Vec 4) : ℝ :=
  Real.sqrt (1 - (1 - param) * normal 2 ^ 2)

end Cartan.SlabForceCone
