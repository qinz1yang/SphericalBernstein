import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.PatchHausdorffGramDensity
import Cartan.Lib.EuclidVarDivergence

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.PhysicalChordGauge

open PhysicalDistanceHomotopy

def halfDim (dim : ℕ) := (dim + 4) / 2

def traceCap (dim : ℕ) : ℝ := if dim = 4 then 1 / 2500000000 else 1 / 10 ^ 8

def areaCap (dim : ℕ) : ℝ := 33 / 32 * (if dim = 4 then 60 else 42)

def curvatureCap (dim : ℕ) : ℝ := ((dim + 4 : ℕ) : ℝ) ^ 2 + 1

def drift (dim : ℕ) : ℝ := if dim = 4 then 30 else 9

def reaction (dim : ℕ) : ℝ := 2 * drift dim ^ 2 + 320 * drift dim

def sampleTime (dim : ℕ) : ℝ := if dim = 4 then 1 / 3400 else 1 / 700

def areaMeasure {amb : ℕ} (half : ℕ) (surface : Set (Vec amb)) : Measure (Vec amb) :=
  (PatchHausdorffArea.normalization (2 * half))⁻¹ •
    (μH[(2 * half : ℕ)] : Measure (Vec amb)).restrict surface

def ClosedCharts {amb : ℕ} (half : ℕ) (surface : Set (Vec amb)) : Prop :=
  IsCompact surface ∧ IsEuclideanSubmanifold (E := Vec (2 * half)) 2 surface

def CurvatureBound {amb : ℕ} (surface : Set (Vec amb)) (bound : ℝ) : Prop :=
  ∀ point ∈ surface, ‖meanCurvatureT surface point‖ ^ 2 ≤ bound

def testLaplacian {amb : ℕ} (surface : Set (Vec amb)) (test : Vec amb → ℝ) (point : Vec amb) : ℝ :=
  let frame := tangentFrameT surface point
  (∑ index, fderiv ℝ (fderiv ℝ test) point (frame index) (frame index)) +
    fderiv ℝ test point (meanCurvatureT surface point)

def WeakBound {amb : ℕ} (half : ℕ) (surface : Set (Vec amb)) (density : Vec amb → ℝ)
    (loss gradientLoss : ℝ) : Prop :=
  ∀ test : Vec amb → ℝ, ContDiff ℝ 2 test → (∀ point ∈ surface, 0 ≤ test point) →
    let measure := areaMeasure half surface
    (-loss) * (∫ point, density point * test point ∂measure) -
      gradientLoss * (∫ point, density point * ‖fderiv ℝ test point‖ ∂measure) ≤
      ∫ point, density point * testLaplacian surface test point ∂measure

def peak (half : ℕ) (scale : ℝ) : ℝ := 1 / (4 * Real.pi * scale) ^ half

def moment {amb : ℕ} (half : ℕ) (surface : Set (Vec amb)) (density : Vec amb → ℝ)
    (anchor : Vec amb) (scale : ℝ) : ℝ :=
  ∫ point, density point * (peak half scale * Real.exp (-(‖point - anchor‖ ^ 2) / (4 * scale)))
    ∂areaMeasure half surface

def LowerRate (momentFn : ℝ → ℝ) (constant singular : ℝ) : Prop :=
  ∀ scale : ℝ, 0 < scale → DifferentiableAt ℝ momentFn scale ∧
    -(constant + singular / Real.sqrt scale) * momentFn scale ≤ deriv momentFn scale

structure MomentBounds (half : ℕ) (value trace mass area : ℝ) (weighted unit : ℝ → ℝ) : Prop where
  diagonal : Tendsto weighted (𝓝[>] (0 : ℝ)) (𝓝 (value + trace ^ 2))
  splitMass : ∀ scale : ℝ, 0 < scale → weighted scale ≤ peak half scale * mass + trace ^ 2 * unit scale
  unitMass : ∀ scale : ℝ, 0 < scale → unit scale ≤ peak half scale * area

def envelope (half : ℕ) (loss gradientLoss curvature small large trace mass area : ℝ) : ℝ :=
  Real.exp ((curvature / 4 + loss) * small +
    2 * (gradientLoss * Real.sqrt half) * Real.sqrt small) *
    (peak half small * mass + trace ^ 2 * (peak half large * area) *
      Real.exp (curvature / 4 * (large - small)))

variable (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim)

def graphSet : Set (Vec (dim + 6)) :=
  Round.inSpace (Round.graph (PhysicalSignedTube.surface dim center) normal height)

def energy (point : Vec (dim + 6)) : ℝ :=
  let foot := Function.invFunOn (fun base => Round.normalPoint base (normal base) (height base))
    (Round.inSpace (PhysicalSignedTube.surface dim center)) point
  let ray := Round.normalDirection foot (normal foot) (height foot)
  ‖tangentProjectionT (graphSet dim center normal height) point ray‖ ^ 2 + (160 * height foot) ^ 2

theorem energy_nonneg (point : Vec (dim + 6)) : 0 ≤ energy dim center normal height point :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

structure GraphFacts : Prop where
  charts : ClosedCharts (halfDim dim) (graphSet dim center normal height)
  continuousEnergy : ContinuousOn (energy dim center normal height) (graphSet dim center normal height)
  energyMass : (∫ point, energy dim center normal height point
    ∂areaMeasure (halfDim dim) (graphSet dim center normal height)) = distanceMass dim center height
  areaBound : (areaMeasure (halfDim dim) (graphSet dim center normal height)).real univ ≤ areaCap dim
  areaFormula : ∀ other : Height dim, SignedC2 dim center other →
    (∀ base ∈ Round.inSpace (PhysicalSignedTube.surface dim center), |other base| < 1 / 1024) →
    (areaMeasure (halfDim dim) (graphSet dim center normal other)).real univ = graphArea dim center other
  gateIff : ∀ radius : ℝ, 0 ≤ radius → (Gate dim center height radius ↔
    ∀ point ∈ graphSet dim center normal height, energy dim center normal height point ≤ radius ^ 2)

end Cartan.PhysicalChordGauge
