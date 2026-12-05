import Cartan.Lib.AngularProductCylinder

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Cartan.AngularCylinder

def radialVariable (param time : ℝ) : ℝ :=
  if param = 0 then Real.exp time else Real.sqrt param * Real.sinh time

def timeStrip (param lower upper : ℝ) : Set ℝ := radialVariable param ⁻¹' Set.Icc lower upper

def radialDrift (param time : ℝ) : ℝ :=
  let radial := radialVariable param time
  (3 - 5 * radial ^ 2) / (radial * Real.sqrt (radial ^ 2 + param))

def radialWeight (param time : ℝ) : ℝ :=
  let radial := radialVariable param time
  (1 / radial ^ 5) * (if param = 0 then Real.exp (-3 / (2 * radial ^ 2))
    else Real.rpow (1 + param / radial ^ 2) (-(5 + 3 / param) / 2))

def angularChamber : Set ℝ := Set.Icc 0 (Real.pi / 6)

def angularEnergy (param divisor : ℝ) (profile : ℝ × ℝ → ℝ) : ℝ :=
  ∫ time in timeStrip param (1 / 3) 12,
    (radialWeight param time / divisor) * ∫ angle in angularChamber,
      (fderiv ℝ profile (time, angle) (0, 1)) ^ 2 * (3 * Real.cos (3 * angle))

def stripResponse (speed curvature width : ℝ) : ℝ :=
  2 * ((15 / 16 : ℝ) ^ 2 / speed ^ 2 - (23 + 2 * curvature) * width)

def stripHeight (speed curvature traceSize width divisor energy force : ℝ) : ℝ :=
  let response := stripResponse speed curvature width
  let sliceBound := 1 / 2 ^ 41 + 2 * Real.sqrt (2 ^ 18 * divisor / width) * energy
  (response * sliceBound + (1 + speed) * force * width ^ 2) / (response - traceSize * width ^ 2)

structure SignedStrip {size : ℕ} (graph : LevelGraph size) (param : ℝ)
    (meridian : ℝ × ℝ → Vector size) (speed curvature traceSize force : ℝ) : Prop where
  closed_slab : IsClosed {point ∈ graph.carrier | point.1 ∈ timeStrip param (1 / 3) 12}
  regular : ∀ time ∈ timeStrip param (1 / 3) 12, ∀ angle ∈ angularChamber,
    ContDiffAt ℝ 1 meridian (time, angle)
  section_points : ∀ time ∈ timeStrip param (1 / 3) 12, ∀ angle ∈ angularChamber,
    (time, meridian (time, angle)) ∈ graph.carrier
  representatives : ∀ point ∈ graph.carrier, point.1 ∈ timeStrip param (1 / 3) 12 →
    ∃ angle ∈ angularChamber,
      |graph.distance point| = |graph.distance (point.1, meridian (point.1, angle))|
  seam : ∀ time ∈ timeStrip param (1 / 3) 12, graph.distance (time, meridian (time, 0)) = 0
  wall_lipschitz : ∀ time ∈ timeStrip param (1 / 3) 12, ∀ angle ∈ angularChamber,
    |fderiv ℝ (fun label : ℝ × ℝ => graph.distance (label.1, meridian label)) (time, angle) (0, 1)| ≤ 2
  geometry : ∀ point ∈ graph.carrier, point.1 ∈ timeStrip param (1 / 3) 12 →
    graph.positivePairing point ∧ graph.slope point ≤ 1 / 16 ∧ length (grad graph.distance point) ≤ speed ∧
    hessianBound graph.distance point curvature ∧ |weightedMean (radialDrift param) graph.defining point| ≤ force
  parallel : ∃ centerTrace quotient : Point size → ℝ, ∀ point ∈ graph.carrier,
    point.1 ∈ timeStrip param (1 / 3) 12 → |centerTrace point| ≤ force ∧ |quotient point| ≤ traceSize ∧
      parallelTrace (radialDrift param) graph.distance point = centerTrace point + graph.distance point * quotient point

end Cartan.AngularCylinder
