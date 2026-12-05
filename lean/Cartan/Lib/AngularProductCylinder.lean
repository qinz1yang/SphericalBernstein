import Mathlib

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder

abbrev Vector (size : ℕ) := EuclideanSpace ℝ (Fin size)
abbrev Point (size : ℕ) := ℝ × Vector size

def pairing {size : ℕ} (left right : Point size) : ℝ :=
  left.1 * right.1 + inner ℝ left.2 right.2

def length {size : ℕ} (vec : Point size) : ℝ := Real.sqrt (pairing vec vec)

def tangent {size : ℕ} (point vec : Point size) : Point size :=
  (vec.1, vec.2 - inner ℝ point.2 vec.2 • point.2)

def grad {size : ℕ} (field : Point size → ℝ) (point : Point size) : Point size :=
  tangent point (fderiv ℝ field point (1, 0), gradient (fun pos => field (point.1, pos)) point.2)

def hessian {size : ℕ} (field : Point size → ℝ) (point left right : Point size) : ℝ :=
  pairing (fderiv ℝ (grad field) point (tangent point left)) (tangent point right)

def third {size : ℕ} (field : Point size → ℝ) (point first second last : Point size) : ℝ :=
  fderiv ℝ (fun pos => hessian field pos second last) point (tangent point first)

def hessianBound {size : ℕ} (field : Point size → ℝ) (point : Point size) (bound : ℝ) : Prop :=
  ∀ left right : Point size, |hessian field point left right| ≤ bound * length left * length right

def thirdBound {size : ℕ} (field : Point size → ℝ) (point : Point size) (bound : ℝ) : Prop :=
  ∀ first second last : Point size, inner ℝ point.2 second.2 = 0 → inner ℝ point.2 last.2 = 0 →
    |third field point first second last| ≤ bound * length first * length second * length last

def unitNormal {size : ℕ} (level : Point size → ℝ) (point : Point size) : Point size :=
  (length (grad level point))⁻¹ • grad level point

def levelProjection {size : ℕ} (level : Point size → ℝ) (point vec : Point size) : Point size :=
  let projected := tangent point vec
  let normal := unitNormal level point
  projected - pairing projected normal • normal

def weightedMean {size : ℕ} (drift : ℝ → ℝ) (level : Point size → ℝ) (point : Point size) : ℝ :=
  let entry := fun vec => hessian level point (levelProjection level point vec)
    (levelProjection level point vec)
  0 - (entry (1, 0) + ∑ index : Fin size, entry (0, EuclideanSpace.single index 1)) /
    length (grad level point) - drift point.1 * (unitNormal level point).1

def parallelTrace {size : ℕ} (drift : ℝ → ℝ) (distance : Point size → ℝ) (point : Point size) :=
  length (grad distance point) * weightedMean drift distance point

structure LevelGraph (size : ℕ) where
  tube : Set (Point size)
  tube_open : IsOpen tube
  distance : Point size → ℝ
  defining : Point size → ℝ
  smooth_distance : ContDiffOn ℝ ∞ distance tube
  smooth_defining : ContDiffOn ℝ ∞ defining tube
  angular_unit : ∀ point ∈ tube, ‖point.2‖ = 1 → ‖(grad distance point).2‖ = 1

def LevelGraph.carrier {size : ℕ} (graph : LevelGraph size) : Set (Point size) :=
  {point | point ∈ graph.tube ∧ ‖point.2‖ = 1 ∧ graph.defining point = 0}

def LevelGraph.positivePairing {size : ℕ} (graph : LevelGraph size) (point : Point size) : Prop :=
  0 < pairing (grad graph.distance point) (unitNormal graph.defining point)

def LevelGraph.slope {size : ℕ} (graph : LevelGraph size) (point : Point size) : ℝ :=
  length (levelProjection graph.defining point (grad graph.distance point))

def reflectTime {size : ℕ} (point : Point size) : Point size := (-point.1, point.2)

def admissibleDrift {size : ℕ} (graph : LevelGraph size) (drift : ℝ → ℝ) : Prop :=
  (∀ time ≠ 0, ContDiffAt ℝ 1 drift time ∧ deriv drift time ≤ 0) ∧
  (ContDiffAt ℝ 1 drift 0 ∨
    ((∃ residue : ℝ, 0 ≤ residue ∧ Filter.Tendsto (fun time => time * drift time)
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (𝓝 residue)) ∧
      ∀ point ∈ graph.tube, reflectTime point ∈ graph.tube ∧
        graph.distance (reflectTime point) = graph.distance point ∧
        graph.defining (reflectTime point) = graph.defining point))

def bindingDecay {size : ℕ} (graph : LevelGraph size) : Prop :=
  ∀ error : ℝ, 0 < error → ∃ cutoff : ℝ, ∀ point ∈ graph.carrier, cutoff ≤ |point.1| →
    |graph.distance point| + graph.slope point ≤ error

structure SlopeTubeBounds {size : ℕ} (graph : LevelGraph size) (drift : ℝ → ℝ)
    (centerTrace quotient prescribed : Point size → ℝ)
    (speed curvature thirdSize traceSize traceGrad force forceGrad : ℝ) : Prop where
  regularity : ContDiffOn ℝ 1 centerTrace graph.tube ∧ ContDiffOn ℝ 1 quotient graph.tube ∧
    ContDiffOn ℝ 1 prescribed graph.tube
  ambient : ∀ point ∈ graph.tube, ‖point.2‖ = 1 →
    length (grad graph.distance point) ≤ speed ∧ hessianBound graph.distance point curvature ∧
    thirdBound graph.distance point thirdSize ∧ |quotient point| ≤ traceSize ∧
    length (grad quotient point) ≤ traceGrad ∧ |centerTrace point| ≤ force ∧
    |prescribed point| ≤ force ∧ length (grad centerTrace point) ≤ forceGrad ∧
    length (grad prescribed point) ≤ forceGrad
  parallel : ∀ point ∈ graph.tube, ‖point.2‖ = 1 → point.1 ≠ 0 →
    parallelTrace drift graph.distance point = centerTrace point + graph.distance point * quotient point
  equation : ∀ point ∈ graph.carrier, point.1 ≠ 0 → weightedMean drift graph.defining point = prescribed point

end Cartan.AngularCylinder
