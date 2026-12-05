import Cartan.Defs
import Cartan.Lib.BindingSpeedEstimates

namespace Cartan.Spec

/-- A smooth field along a compact regular surface preserves weighted bounds for displacement from a fixed point and for the first derivatives of a parametrization into that surface. -/
def folded_binding_compact_field_pullback : Prop :=
  ∀ (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 1))), Cartan.Round.ClosedSurface dim surface → ∀ (Target : Type) [NormedAddCommGroup Target] [NormedSpace ℝ Target] (field : Cartan.Vec (dim + 2) → Target), Cartan.Round.SmoothAlong dim (Cartan.Round.inSpace surface) field → ∀ (weight : ℝ → ℝ) (pole : Cartan.Vec (dim + 2)) (point : Cartan.Field (Cartan.Vec (dim + 2))), pole ∈ Cartan.Round.inSpace surface → (∀ logq label, label ∈ Cartan.SharpContinuation.labels → point logq label ∈ Cartan.Round.inSpace surface) → Cartan.BindingSpeedEstimates.ScaledValue weight (fun logq label => point logq label - pole) → Cartan.BindingSpeedEstimates.ScaledDifferential weight point → Cartan.BindingSpeedEstimates.ScaledValue weight (fun logq label => field (point logq label) - field pole) ∧ Cartan.BindingSpeedEstimates.ScaledDifferential weight (fun logq label => field (point logq label))

end Cartan.Spec
