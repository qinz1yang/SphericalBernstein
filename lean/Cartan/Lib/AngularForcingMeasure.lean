import Cartan.Lib.ReflectedAxialLift

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.Axial

open Cartan.Round

def angleAt (point : Space 7) := ‖horizontal point‖⁻¹ • horizontal point

def sliceProjection (normal : Space 7 → Space 7) (point : Space 7) : Space 6 :=
  let angle := angleAt point
  let projected := horizontal (normal point)
  projected - ⟪projected, angle⟫_ℝ • angle

def angularDisplace (normal : Space 7 → Space 7) (point : Space 7) (height : ℝ) : Space 7 :=
  let projected := sliceProjection normal point
  appendReal (Real.cos height • horizontal point +
    (Real.sin height * ‖horizontal point‖ / ‖projected‖) • projected) (axial point)

def interior (surface : Set (Cartan.Sphere 6)) := {point ∈ surface | axial point.val ∈ Ioo 0 1}

def cylinderChart (scale : ℝ) (patch : Patch 5 7) (base : Space 5) : Space 7 :=
  let point := patch.chart base
  let radius := axial point / ‖horizontal point‖
  appendReal (angleAt point) (if scale = 0 then Real.log radius else Real.arsinh (radius / Real.sqrt scale))

def weightedElement (scale : ℝ) (chart : Space 5 → Space 7) (base : Space 5) :=
  let vector : Space 7 := axis (Fin.last 6)
  let point := chart base
  let perpendicular := vector - axial point • point - tangentPart chart base vector
  compactWeight scale (axial point) ‖perpendicular‖ * areaElement chart base

def angularAreaChange (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (time : ℝ) : ℝ :=
  ∫ point in interior surface,
    (let patch := patchAt 5 (inSpace surface) point.val
     let moved := fun base => angularDisplace normal (patch.chart base) (time * speed (patch.chart base))
     (weightedElement scale moved patch.base - weightedElement scale patch.chart patch.base) /
       areaElement patch.chart patch.base) ∂μH[5]

def forcingFunctional (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) : ℝ :=
  -∫ point in interior surface,
    (let component := axial (normal point.val)
     ‖horizontal point.val‖ * ‖sliceProjection normal point.val‖ * force scale surface normal point.val * speed point.val *
       compactWeight scale (axial point.val) component / normalLength scale component ^ 2) ∂μH[5]

def energySquared (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) : ℝ :=
  ∫ point in interior surface,
    (let patch := patchAt 5 (inSpace surface) point.val
     let inverse := (metric (cylinderChart scale patch) patch.base)⁻¹
     let covector := first (speed ∘ patch.chart) patch.base
     compactWeight scale (axial point.val) (axial (normal point.val)) *
       (speed point.val ^ 2 + ∑ row, ∑ col, covector row * inverse row col * covector col)) ∂μH[5]

def forcingBudget (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) : ℝ :=
  8 * ∫ point in interior surface,
    (‖horizontal point.val‖ ^ 2 / normalLength scale (axial (normal point.val)) *
      force scale surface normal point.val ^ 2 * axial point.val ^ 3) ∂μH[5]

def InteriorTest (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) : Prop :=
  SmoothAlong 5 (inSpace surface) speed ∧ ∀ point ∈ surface, point.val ∈ closure (Function.support speed ∩ inSpace surface) →
    point ∈ interior surface ∧ 0 < ‖sliceProjection normal point.val‖

end Cartan.Axial
