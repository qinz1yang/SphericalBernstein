import Cartan.Lib.MovingWindowForms

noncomputable section

open MeasureTheory

namespace Cartan.CylinderWindowFlux

def radialWidth (upper : ℝ) : ℝ := (Real.log 16 - Real.log (leftCut upper)) / 256

def angularWidth : ℝ := Real.pi / (6 * 56)

def radialPoint (upper index : ℝ) : ℝ := Real.log (leftCut upper) + radialWidth upper * index

def referenceHeight (param ref : ℝ) (test : Folded.chamberTests) (logq label : ℝ) : ℝ :=
  √(MovingWindowForms.radialMass param logq / MovingWindowForms.radialMass ref logq) *
    test.val (logq, label)

def physicalCell (moving : MovingData) (param upper : ℝ) (test : Folded.chamberTests)
    (cell : Cell .cylinder) : ℝ :=
  let height : Field ℝ := fun logq label => test.val (logq, label)
  squareIntegral fun time angle =>
    let logq := radialPoint upper (cell.row.val + time)
    let label := angularWidth * (cell.col.val + angle)
    let velocity : Coords 2 := ![timeRate param logq * derivAxis 0 height logq label,
      derivAxis 1 height logq label]
    radialWidth upper * angularWidth * (MovingWindowForms.radialMass param logq *
      Real.cos (3 * label) * (shiftedForm moving param (-1/256) logq label).eval velocity (height logq label))

def cellEnergy (moving : MovingData) (param ref upper : ℝ) (flux : Flux) (adjust : Bool)
    (test : Folded.chamberTests) (cell : Cell .cylinder) : ℝ :=
  let height := MovingWindowForms.cellHeight param ref upper cell test
  cellBilinear (cylinderCellForm moving param ref upper (-1/256) flux adjust cell)
    cell.weight height height

def radialFace (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests)
    (face : Fin 257) (col : Fin 56) : ℝ :=
  let start := Real.log (leftCut upper)
  let logq := radialPoint upper face.val
  let amplitude := if face = 0 then
      -tailExponent upper / 4 * MovingWindowForms.radialMass ref start * timeRate param start * angularWidth
    else if face.val = 256 then 0 else flux.radial face col
  amplitude * ∫ angle in (0 : ℝ)..1,
    let label := angularWidth * (col.val + angle)
    Real.cos (3 * label) * (referenceHeight param ref test logq label) ^ 2

def angularFace (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests)
    (row : Fin 256) (face : Fin 57) : ℝ :=
  let amplitude := if face.val = 0 ∨ face.val = 56 then 0 else flux.angular row face
  let label := angularWidth * face.val
  amplitude * ∫ time in (0 : ℝ)..1,
    let logq := radialPoint upper (row.val + time)
    MovingWindowForms.radialMass ref logq * radialWidth upper * (referenceHeight param ref test logq label) ^ 2

def cellBoundary (radial : Fin 257 → Fin 56 → ℝ) (angular : Fin 256 → Fin 57 → ℝ)
    (cell : Cell .cylinder) : ℝ :=
  radial cell.row.succ cell.col - radial cell.row.castSucc cell.col +
    (angular cell.row cell.col.succ - angular cell.row cell.col.castSucc)

def exteriorFlux (radial : Fin 257 → Fin 56 → ℝ) (angular : Fin 256 → Fin 57 → ℝ) : ℝ :=
  (∑ col : Fin 56, (radial (Fin.last 256) col - radial 0 col)) +
    ∑ row : Fin 256, (angular row (Fin.last 56) - angular row 0)

end Cartan.CylinderWindowFlux
