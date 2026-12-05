import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedSlabOrbitRecovery

noncomputable section

open Set

namespace Cartan.FoldedDoubledRayCone

open AngularCylinder FoldedCenterPreparation FoldedDoubledRayAtlas
open FoldedSlabOrbitRecovery (Fiber fiberDomain)

abbrev Source := ℝ × Fiber

def domain : Set Source := univ ×ˢ fiberDomain

def spatial (ray : RayMap) (time : ℝ) (pair : Fiber) : Vec 6 :=
  ‖pair.1‖ • ray (time, direction pair.1, pair.2)

def cone (ray : RayMap) (site : Source) : Point 6 := (site.1, spatial ray site.1 site.2)

def timeSquare (param time : ℝ) : ℝ :=
  let radius := Real.sqrt param * Real.sinh time
  radius ^ 2 / (1 + radius ^ 2)

def OnUnitRays (ray : RayMap) (property : Point 6 → ℝ → Prop) : Prop :=
  ∀ (time : ℝ) (input : Vec 5), ‖input‖ = 1 → ∀ amplitude : ℝ, |amplitude| < 1 / 2 ^ 22 →
    property (time, ray (time, input, amplitude)) amplitude

structure SquareSamples (param : ℝ) (sectionMap : Field (Vec 4)) (ray : RayMap) : Prop where
  value : ∀ time label, label ∈ SharpContinuation.labels → ∀ rotation amplitude,
    |amplitude| < 1 / 2 ^ 22 → ray (time, sourceDirection rotation label, amplitude) =
      FoldedSlabSpectralDistance.place rotation
        (parallelSlice (sliceAtSquare sectionMap) (timeSquare param time) label amplitude)
  unit : OnUnitRays ray (fun point _ => ‖point.2‖ = 1)

def MeridianChords (sectionMap : Field (Vec 4)) : Prop :=
  ∀ square ∈ Ico (0 : ℝ) 1, ∀ anchor ∈ FoldedSquareTube.rectangle,
    let sample := FoldedSquareTube.strip (sliceAtSquare sectionMap) square
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ FoldedSquareTube.rectangle,
      dist anchor other ≤ bound * dist (sample anchor) (sample other)

def FiberChords (ray : RayMap) : Prop :=
  ∀ time, ∀ anchor ∈ fiberDomain, ∃ bound : ℝ, 0 ≤ bound ∧ ∀ other ∈ fiberDomain,
    dist anchor other ≤ bound * dist (spatial ray time anchor) (spatial ray time other)

end Cartan.FoldedDoubledRayCone
