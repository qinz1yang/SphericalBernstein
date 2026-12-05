import Cartan.Lib.FoldedSharpStripEstimates

noncomputable section

namespace Cartan.FoldedSharpLevelCoordinates

open AngularCylinder Set
open scoped Matrix.Norms.Frobenius

def orbitRay (sectionMap : Field (Vec 4)) (rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (logq label amplitude : ℝ) : Vec 6 :=
  let sample := parallelSlice (Folded.sectionSlice sectionMap) logq label amplitude
  let block := conjugate rotation (frame !₂[sample 0, sample 1, 0, 0, 0])
  WithLp.toLp 2 (Fin.snoc (frame.symm block).ofLp (sample 2))

structure Presentation (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (graph : LevelGraph 6) : Prop where
  normalize : ∀ point ∈ graph.tube, point.2 ≠ 0 ∧ (point.1, direction point.2) ∈ graph.tube
  on_ray : ∀ logq label, label ∈ SharpContinuation.labels → ∀ amplitude : ℝ,
    |amplitude| < 1 / 2 ^ 22 → ∀ rotation time, |time| = stripTime param (Real.exp logq) →
      let point : Point 6 := (time, orbitRay sectionMap rotation logq label amplitude)
      point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ graph.distance point = amplitude ∧
        graph.defining point = amplitude - height logq label
  covers : ∀ point ∈ graph.tube, ‖point.2‖ = 1 → point.1 ≠ 0 →
    ∃ logq label amplitude rotation, label ∈ SharpContinuation.labels ∧ |amplitude| < 1 / 2 ^ 22 ∧
      |point.1| = stripTime param (Real.exp logq) ∧ point.2 = orbitRay sectionMap rotation logq label amplitude
  carrier_eq : graph.carrier = closure {point : Point 6 | ∃ logq label rotation,
    label ∈ SharpContinuation.labels ∧ |point.1| = stripTime param (Real.exp logq) ∧
      point.2 = orbitRay sectionMap rotation logq label (height logq label)}
  meridian_regular : DifferentiableOn ℝ (Function.uncurry (fun logq label =>
    parallelSlice (Folded.sectionSlice sectionMap) logq label (height logq label)))
      (univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6))

end Cartan.FoldedSharpLevelCoordinates
