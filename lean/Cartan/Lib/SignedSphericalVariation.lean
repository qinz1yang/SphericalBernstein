import Cartan.Lib.CartanOrbitSection

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Polar

open Cartan.Round

def equator (dim : ℕ) : Set (Cartan.Sphere (dim + 5)) := {point | nonaxial dim point.val (Fin.last 5) = 0}

def regularBand (dim : ℕ) : Set (Space (dim + 6)) := {point | ‖nonaxial dim point‖ ∈ Ioo 0 1}

def variedSurface {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (family : ℝ × Space (dim + 6) → Space (dim + 6)) (time : ℝ) : Set (Cartan.Sphere (dim + 5)) :=
  Subtype.val ⁻¹' ((fun point => family (time, point)) '' inSpace surface)

def SignedDeformation {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5)))
    (family : ℝ × Space (dim + 6) → Space (dim + 6)) : Prop :=
  (∀ point ∈ inSpace surface, family (0, point) = point) ∧
  (∀ point (patch : Patch (dim + 4) (dim + 6)), patch.At (inSpace surface) point →
    ContDiffAt ℝ ∞ (fun arg : ℝ × Space (dim + 4) => family (arg.1, patch.chart arg.2)) (0, patch.base)) ∧
  ∃ support : Set (Space (dim + 6)), IsCompact support ∧ support ⊆ inSpace surface ∩ regularBand dim ∧
    ∃ radius : ℝ, 0 < radius ∧ ∀ time : ℝ, |time| < radius →
      (∀ point ∈ inSpace surface, ‖family (time, point)‖ = 1) ∧
      (∀ point ∈ inSpace surface \ support, family (time, point) = point) ∧
      Invariant dim (variedSurface surface family time) ∧ Cartan.sigma '' variedSurface surface family time = variedSurface surface family time

def NegativeSignedVariation {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 5))) : Prop :=
  ∃ family, SignedDeformation surface family ∧ ∃ value : ℝ, value < 0 ∧
    HasDerivAt (deriv (fun time => (Cartan.area (variedSurface surface family time)).toReal)) value 0

end Cartan.Polar
