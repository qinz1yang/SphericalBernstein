import Cartan.Lib.RoundHausdorffVariation

noncomputable section

namespace Cartan.RoundGramVariation

open Cartan.Round

def patchRatio {dim amb : ℕ} (patch : Patch dim amb) (normal : Space amb → Space amb)
    (speed : Space amb → ℝ) (time : ℝ) : ℝ :=
  let moved := graphChart patch.chart (normal ∘ patch.chart) (fun base => time * speed (patch.chart base))
  Cartan.Axial.areaElement moved patch.base / Cartan.Axial.areaElement patch.chart patch.base

def surfaceRatio {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1)))
    (normal : Space (dim + 2) → Space (dim + 2)) (speed : Space (dim + 2) → ℝ)
    (point : Cartan.Sphere (dim + 1)) : ℝ → ℝ :=
  patchRatio (patchAt dim (inSpace surface) point.val) normal speed

def matrixRatio {dim : ℕ} (gram operator : Square dim) (value : ℝ) (slope : Fin dim → ℝ)
    (time : ℝ) : ℝ :=
  let tangent := Real.cos (time * value) • (1 : Square dim) - Real.sin (time * value) • operator
  let moved := tangent.transpose * gram * tangent + (time ^ 2) • Matrix.vecMulVec slope slope
  Real.sqrt moved.det / Real.sqrt gram.det

def indexDensity {dim : ℕ} (gram operator : Square dim) (value : ℝ) (slope : Fin dim → ℝ) : ℝ :=
  dotProduct slope (gram⁻¹.mulVec slope) - ((operator * operator).trace + (dim : ℝ)) * value ^ 2

def ContinuousTimeJetOn {Point : Type*} [TopologicalSpace Point] (family : Point → ℝ → ℝ)
    (carrier : Set Point) (radius : ℝ) : Prop :=
  let interval := Set.Ioo (-radius) radius
  let strip := interval.prod carrier
  (∀ point ∈ carrier, ∀ time ∈ interval, ContDiffAt ℝ 2 (family point) time) ∧
    ContinuousOn (fun pair : ℝ × Point => family pair.2 pair.1) strip ∧
    ContinuousOn (fun pair : ℝ × Point => deriv (family pair.2) pair.1) strip ∧
    ContinuousOn (fun pair : ℝ × Point => deriv (deriv (family pair.2)) pair.1) strip

end Cartan.RoundGramVariation
