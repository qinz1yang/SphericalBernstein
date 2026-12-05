import Cartan.Defs
import Cartan.Lib.SignedStripBarrierCalculus

namespace Cartan.Spec

/-- On a closed graph slab between two bounded end slices, a contact inequality for both signed quadratic tests bounds the absolute height throughout the slab after absorbing the trace term. -/
def compact_signed_strip_quadratic_comparison : Prop :=
  ∀ (size : ℕ) (graph : Cartan.AngularCylinder.LevelGraph size) (buffer : Set ℝ) (center width left right boundary response source traceSize : ℝ), 0 < width → 0 ≤ boundary → 0 ≤ source → 0 ≤ traceSize → traceSize * width ^ 2 < response → IsClosed {point ∈ graph.carrier | point.1 ∈ buffer} → Set.Icc (center - width) (center + width) ⊆ buffer → left ∈ Set.Icc (center - width) center → right ∈ Set.Icc center (center + width) → (∀ point ∈ graph.carrier, (point.1 = left ∨ point.1 = right) → |graph.distance point| ≤ boundary) → (∀ point ∈ graph.carrier, point.1 ∈ Set.Icc left right → ∀ (sign scale : ℝ), |sign| = 1 → 0 < scale → IsLocalMaxOn (Cartan.AngularCylinder.stripQuadraticTest graph.distance center sign scale) graph.carrier point → response * scale ≤ source + traceSize * |graph.distance point|) → ∀ point ∈ graph.carrier, point.1 ∈ Set.Icc left right → |graph.distance point| ≤ (response * boundary + source * width ^ 2) / (response - traceSize * width ^ 2)

end Cartan.Spec
