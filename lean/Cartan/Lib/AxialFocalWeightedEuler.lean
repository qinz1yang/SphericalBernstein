import Cartan.Lib.FoldedAxialBarrierContact
import Cartan.Lib.FoldedCenterPreparation

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.AxialFocalWeightedEuler

abbrev Plane := ℝ × ℝ
abbrev Density := Plane × (ℝ × Plane) → ℝ

def wall : ℝ := Real.pi / 6

def width : ℝ := 1 / 2 ^ 18

def sites : Set Plane := Ico (0 : ℝ) (3 / 8) ×ˢ Ioc (0 : ℝ) wall

def coordinates (site : Plane) : Plane := (site.1, wall - site.2)

def fold (point : Plane) : Plane := (|point.1|, wall - |point.2|)

def reflected (value : Plane → ℝ) (point : Plane) := value (fold point)

def barrier (amp : ℝ) (site : Plane) := amp * FoldedAxialBarrierContact.profile site.1

def inward (site : Plane) (step : ℝ) : Plane := (site.1 + step, wall - site.2 + step)

def positiveSteps : Filter ℝ := 𝓝[>] (0 : ℝ)

def weight (order : ℕ) (point : Plane) := point.1 ^ order * point.2

def slope (field : Plane → ℝ) (point : Plane) : Plane :=
  (deriv (fun radial => field (radial, point.2)) point.1,
   deriv (fun angular => field (point.1, angular)) point.2)

def momentum (density : Density) (point : Plane) (height : ℝ) : Plane → Plane :=
  slope (fun velocity => density (point, height, velocity))

def faceEuler (order : ℕ) (density : Density) (mass field : Plane → ℝ) (point : Plane) : ℝ :=
  let flux := fun base => momentum density base (field base) (slope field base)
  let radial := (slope (fun base => (flux base).1) point).1
  let angular := (slope (fun base => (flux base).2) point).2
  let direct := deriv (fun height => density (point, height, slope field point)) (field point)
  let axialDrift := if point.1 = 0 then radial else (flux point).1 / point.1
  let focalDrift := if point.2 = 0 then angular else (flux point).2 / point.2
  (radial + angular - direct + order * axialDrift + focalDrift) / mass point

def EvenAxes (field : Plane → ℝ) : Prop :=
  (∀ radial angular, field (-radial, angular) = field (radial, angular)) ∧
    ∀ radial angular, field (radial, -angular) = field (radial, angular)

structure RegularDensity (domain : Set Plane) (density : Density) (mass : Plane → ℝ) : Prop where
  smooth : ∀ point ∈ domain, ∀ height : ℝ, |height| < width → ∀ velocity : Plane,
    ContDiffAt ℝ 2 density (point, height, velocity)
  positive : ∀ point ∈ domain, 0 < mass point
  continuousMass : ContinuousOn mass domain
  convex : ∀ point ∈ domain, ∀ height : ℝ, |height| < width →
    ConvexOn ℝ univ (fun velocity : Plane => density (point, height, velocity))
  axial : ∀ point ∈ domain, point.1 = 0 → ∀ height : ℝ, |height| < width → ∀ angular : ℝ,
    (momentum density point height (0, angular)).1 = 0
  focal : ∀ point ∈ domain, point.2 = 0 → ∀ height : ℝ, |height| < width → ∀ radial : ℝ,
    (momentum density point height (radial, 0)).2 = 0

def Factors (points : Field (Vec 3)) (param : ℝ) (order : ℕ) (domain : Set Plane)
    (density : Density) (mass : Plane → ℝ) : Prop :=
  ∀ point ∈ domain, 0 < point.1 → 0 < point.2 →
    let logq := Real.log point.1
    let label := wall - point.2
    let jacobian := point.1 * weight order point
    (timeWeight param logq / timeRate param logq * Real.cos (3 * label) *
      (measureSlice points param logq label).jac = jacobian * mass point) ∧
    ∀ height : ℝ, |height| < width → ∀ velocity : Plane,
      contactDensity points param logq label height (point.1 * velocity.1) (-velocity.2) =
        jacobian * density (point, height, velocity)

end Cartan.AxialFocalWeightedEuler
