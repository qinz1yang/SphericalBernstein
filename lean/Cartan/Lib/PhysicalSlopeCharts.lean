import Cartan.Lib.PhysicalDistanceHomotopy
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

namespace Cartan.PhysicalSlopeCharts

open Metric Set

abbrev Carrier (dim : ℕ) (center : PhysicalCenter) :=
  Round.inSpace (PhysicalSignedTube.surface dim center)

structure BallChart (dim amb : ℕ) (carrier : Set (Vec amb)) where
  param : Vec dim → Vec amb
  coord : Vec amb → Vec dim
  region : Set (Vec amb)
  regionOpen : IsOpen region
  paramRegular : ContDiffOn ℝ 4 param (ball 0 4)
  coordRegular : ContDiffOn ℝ 2 coord region
  image_eq : param '' ball 0 4 = carrier ∩ region
  leftInverse : LeftInvOn coord param (ball 0 4)

def RegularRay {dim amb : ℕ} (param field : Vec dim → Vec amb) : Prop :=
  ContDiffOn ℝ 3 field (ball 0 4) ∧ ∀ base ∈ ball (0 : Vec dim) 4, ∀ angle : ℝ,
    |angle| < 1 / 1024 → Function.Injective (fderiv ℝ (fun point : Vec dim × ℝ =>
      Round.normalPoint (param point.1) (field point.1) point.2) (base, angle))

def density {dim amb : ℕ} (param field : Vec dim → Vec amb) (jet : DivergenceJets.Jet dim) : ℝ :=
  let affine := fun base => jet.2.1 + inner ℝ jet.2.2 (base - jet.1)
  Real.sqrt (Round.metric (Round.graphChart param field affine) jet.1).det

def flux {dim amb : ℕ} (param field : Vec dim → Vec amb) (time : ℝ)
    (jet : DivergenceJets.Jet dim) : Vec dim :=
  let areaSlope := fun value slope => gradient (fun arg => density param field (jet.1, value, arg)) slope
  areaSlope jet.2.1 jet.2.2 - (1 - time) • areaSlope 0 0

def source {dim amb : ℕ} (param field : Vec dim → Vec amb) (time : ℝ)
    (jet : DivergenceJets.Jet dim) : ℝ :=
  let areaHeight := fun value slope => deriv (fun arg => density param field (jet.1, arg, slope)) value
  areaHeight jet.2.1 jet.2.2 - (1 - time) * areaHeight 0 0

def TraceInBox {dim : ℕ} (heightBound slopeBound : ℝ) (trace : Vec dim → ℝ) : Prop :=
  ∀ base ∈ ball (0 : Vec dim) 3, |trace base| ≤ heightBound ∧ ‖gradient trace base‖ ≤ slopeBound

def BoundsOnBox {dim : ℕ} (heightBound slopeBound lower cap : ℝ)
    (areaFlux : DivergenceJets.Jet dim → Vec dim) (areaSource : DivergenceJets.Jet dim → ℝ) : Prop :=
  ∀ base ∈ ball (0 : Vec dim) 3, ∀ value : ℝ, |value| ≤ heightBound →
    ∀ slope : Vec dim, ‖slope‖ ≤ slopeBound →
    let jet : DivergenceJets.Jet dim := (base, value, slope)
    ContDiffAt ℝ 1 areaFlux jet ∧ ContDiffAt ℝ 1 areaSource jet ∧
      ‖fderiv ℝ areaFlux jet‖ ≤ cap ∧ |areaSource jet| ≤ cap ∧
      ∀ vec : Vec dim, lower * ‖vec‖ ^ 2 ≤ inner ℝ vec (DivergenceJets.slopeDerivative areaFlux jet vec)

end Cartan.PhysicalSlopeCharts
