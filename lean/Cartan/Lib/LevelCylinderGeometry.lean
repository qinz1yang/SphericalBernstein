import Cartan.Lib.RoundAxialCoordinates

noncomputable section

open Set
open scoped ContDiff InnerProductSpace

namespace Cartan.Cylinder

open Cartan.Round

def location {dim : ℕ} (time : ℝ) (angle : Space 6) (direction : Space dim) : Space (dim + 6) :=
  join (Real.tanh time • direction) ((Real.cosh time)⁻¹ • angle)

def levels (domain : Set (Space 7)) (equation : Space 7 → ℝ) :=
  {point ∈ domain | 0 < axial point ∧ ‖horizontal point‖ = 1 ∧ equation point = 0}

def liftedLevel (dim : ℕ) (domain : Set (Space 7)) (equation : Space 7 → ℝ) : Set (Space (dim + 6)) :=
  {target | ∃ point ∈ levels domain equation, ∃ direction : Space dim, ‖direction‖ = 1 ∧
    target = location (axial point) (horizontal point) direction}

def productGradient (equation : Space 7 → ℝ) (point : Space 7) : Space 7 :=
  let ambient : Space 7 := WithLp.toLp 2 (first equation point)
  let radial := appendReal (horizontal point) 0
  ambient - ⟪ambient, radial⟫_ℝ • radial

def levelTrace (equation : Space 7 → ℝ) (point : Space 7) : ℝ :=
  let radial := appendReal (horizontal point) 0
  let grad := productGradient equation point
  let normal := ‖grad‖⁻¹ • grad
  ∑ index : Fin 7,
    let vector := axis index - ⟪axis index, radial⟫_ℝ • radial - ⟪axis index, normal⟫_ℝ • normal
    fderiv ℝ (fun base => fderiv ℝ equation base vector) point vector -
      fderiv ℝ equation point radial * ‖horizontal vector‖ ^ 2

def drift (dim : ℕ) (time : ℝ) := ((dim : ℝ) - 1) / Real.tanh time - (dim + 4 : ℝ) * Real.tanh time

def weight (dim : ℕ) (time : ℝ) := Real.sinh time ^ (dim - 1) / Real.cosh time ^ (dim + 4)

def CoordinateGeometry (dim : ℕ) : Prop :=
  (∀ point : Cartan.Sphere (dim + 5), ‖nonaxial dim point.val‖ ∈ Ioo 0 1 →
    ∃! coord : ℝ × Space 6 × Space dim, 0 < coord.1 ∧ ‖coord.2.1‖ = 1 ∧ ‖coord.2.2‖ = 1 ∧
      location coord.1 coord.2.1 coord.2.2 = point.val) ∧
  (∀ (time : ℝ) (angle : Space 6) (direction : Space dim), 0 < time → ‖angle‖ = 1 → ‖direction‖ = 1 →
    ∀ (rate : ℝ) (angular : Space 6) (fiber : Space dim), ⟪angular, angle⟫_ℝ = 0 → ⟪fiber, direction⟫_ℝ = 0 →
      ‖deriv (fun step : ℝ => location (time + step * rate) (angle + step • angular) (direction + step • fiber)) 0‖ ^ 2 =
        (rate ^ 2 + ‖angular‖ ^ 2 + Real.sinh time ^ 2 * ‖fiber‖ ^ 2) / Real.cosh time ^ 2) ∧
  ∀ (chart : Space 5 → Space 7) (base : Space 5) (direction : Space dim), ContDiffAt ℝ ∞ chart base →
    0 < axial (chart base) → ‖direction‖ = 1 → ‖horizontal (chart base)‖ = 1 →
    (∀ index, ⟪horizontal (first chart base index), horizontal (chart base)⟫_ℝ = 0) →
    Real.tanh (axial (chart base)) ^ (dim - 1) * Real.sqrt (metric
      (fun coord => location (axial (chart coord)) (horizontal (chart coord)) direction) base).det =
      weight dim (axial (chart base)) * Real.sqrt (metric chart base).det

def shiftedTime (scale radius : ℝ) := Real.log ((radius + Real.sqrt (radius ^ 2 + scale)) / 2)

def scaledDrift (scale radius : ℝ) := (3 - 5 * radius ^ 2) / (radius * Real.sqrt (scale + radius ^ 2))

def scaledWeight (scale radius : ℝ) := radius⁻¹ ^ 5 *
  (if scale = 0 then Real.exp (-3 / (2 * radius ^ 2)) else (1 + scale / radius ^ 2) ^ (-(5 + 3 / scale) / 2))

def ScalingLaws (dim : ℕ) (scale : ℝ) : Prop :=
  StrictAntiOn (drift dim) (Ioi 0) ∧ ∀ time : ℝ, 0 < time →
    let radius := Real.sqrt scale * Real.sinh time
    HasDerivAt (weight dim) (weight dim time * drift dim time) time ∧
      HasDerivAt (fun value => Real.sqrt scale * Real.sinh value) (Real.sqrt (scale + radius ^ 2)) time ∧
      shiftedTime scale radius = time - Real.log (2 / Real.sqrt scale) ∧
      scaledDrift scale radius = drift dim time ∧ scaledWeight scale radius = weight dim time / scale ^ (5 / 2 : ℝ)

def GaussianCylinderLimit : Prop :=
  let region : Set (ℝ × ℝ) := Ici 0 ×ˢ Ioi 0
  (∀ field ∈ ({shiftedTime, scaledDrift, scaledWeight} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry field) region) ∧
    ∀ radius : ℝ, 0 < radius → shiftedTime 0 radius = Real.log radius ∧ scaledDrift 0 radius = 3 / radius ^ 2 - 5 ∧
      scaledWeight 0 radius = radius⁻¹ ^ 5 * Real.exp (-3 / (2 * radius ^ 2))

end Cartan.Cylinder
