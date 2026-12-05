import Cartan.Lib.FoldedSharpContinuation

noncomputable section

namespace Cartan.FoldedChamberHessianFiber

open Set

structure Fiber where
  curv : Fin 4 → ℝ
  speed : ℝ
  gradient : ℝ

def dataAt (points : Field (Vec 3)) (param logq label : ℝ) : Fiber :=
  let measure := measureSlice points param
  let slice := measure logq label
  ⟨slice.curv, slice.speed, deriv (fun angle => (measure logq angle).speed) label / slice.length⟩

def massRatio (slice : Slice) : ℝ := slice.jac * Real.sqrt (1 + slice.speed ^ 2)

def normalizedSlope (slice : Slice) (time angular : ℝ) : Vec 2 :=
  !₂[angular / slice.length, (time - slice.drift * angular) / Real.sqrt (1 + slice.speed ^ 2)]

def Fiber.density (fiber : Fiber) (height : ℝ) (slope : Vec 2) : ℝ :=
  let stretch := fun index => Real.cos height - fiber.curv index * Real.sin height
  let ratio := Real.sqrt (1 + fiber.speed ^ 2)
  let meridian := slope 0 / stretch 0
  let normal := fiber.speed + ratio * slope 1 + Real.sin height * fiber.gradient * meridian
  (∏ index, stretch index) * Real.sqrt (1 + meridian ^ 2 + normal ^ 2) / ratio

def Fiber.hessian (fiber : Fiber) (height : ℝ) (slope : Vec 2) (value : ℝ) (direction : Vec 2) : ℝ :=
  deriv (deriv (fun amp : ℝ => fiber.density (height + amp * value) (slope + amp • direction))) 0

def Fiber.WithinBudget (fiber : Fiber) : Prop :=
  (∑ index, fiber.curv index ^ 2) ≤ (5001 / 1000 : ℝ) ^ 2 ∧
    Real.sqrt (1 + fiber.speed ^ 2) ≤ 1301 / 1000 ∧ |fiber.gradient| ≤ 2001 / 1000

def Regular (points : Field (Vec 3)) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry points) (univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6)) ∧
    ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      ‖points logq label‖ = 1 ∧ 0 < ‖derivAxis 1 points logq label‖ ∧
        ∀ index, 0 < sliceGap (points logq label) index

def HasFiberDensity (param : ℝ) (points : Field (Vec 3)) : Prop :=
  ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    let slice := measureSlice points param logq label
    ∀ height : ℝ, (∀ index, 0 < Real.cos height - slice.curv index * Real.sin height) →
      ∀ radial angular : ℝ, contactDensity points param logq label height radial angular =
        timeWeight param logq / timeRate param logq * Real.cos (3 * label) * massRatio slice *
          (dataAt points param logq label).density height
            (normalizedSlope slice (timeRate param logq * radial) angular)

def CoefficientsClose (param : ℝ) (reference actual : Field (Vec 3)) (tolerance : ℝ) : Prop :=
  ∀ logq label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    let before := measureSlice reference param logq label
    let after := measureSlice actual param logq label
    (∀ index, |after.curv index - before.curv index| ≤ tolerance) ∧
      |after.speed - before.speed| ≤ tolerance ∧
      |(dataAt actual param logq label).gradient - (dataAt reference param logq label).gradient| ≤ tolerance ∧
      |massRatio after - massRatio before| ≤ tolerance * massRatio before ∧
      ∀ time angular : ℝ, ‖normalizedSlope after time angular - normalizedSlope before time angular‖ ≤
        tolerance * ‖normalizedSlope before time angular‖

end Cartan.FoldedChamberHessianFiber
