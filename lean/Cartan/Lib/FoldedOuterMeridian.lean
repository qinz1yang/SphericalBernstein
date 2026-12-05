import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedAngularSpliceAssembly

noncomputable section

open Set

namespace Cartan.FoldedOuterMeridian

open Folded SharpContinuation FoldedBindingCollar FoldedAngularSpliceAssembly

def logZone (dim : ℕ) (cut : ℝ) : Set ℝ := radiusAt (parameter dim) ⁻¹' Ioi cut

def rayOrbit (dim : ℕ) (sectionMap : Field (Vec 4)) (logq label amount : ℝ) :
    Set (Sphere (dim + 5)) :=
  meridianOrbit dim (sample (parameter dim) sectionMap logq label amount)

def Transverse (dim : ℕ) (sectionMap : Field (Vec 4)) (normal : Vec (dim + 6) → Vec (dim + 6))
    (height : Field ℝ) (cut : ℝ) : Prop :=
  ∃ lower > (0 : ℝ), ∀ logq ∈ logZone dim cut, ∀ label ∈ labels, ∀ axis : Vec dim, ‖axis‖ = 1 →
    let ray := fun amount => meridianPoint axis (sample (parameter dim) sectionMap logq label amount)
    lower ≤ |inner ℝ (normal (ray (height logq label))) (deriv ray (height logq label))|

def Reads (dim : ℕ) (sectionMap : Field (Vec 4)) (surface : Set (Sphere (dim + 5)))
    (cut : ℝ) (angle : Field ℝ) : Prop :=
  ∀ logq ∈ logZone dim cut, ∀ label ∈ labels,
    |angle logq label| ≤ 1 / 2 ^ 18 ∧ ∀ amount : ℝ, |amount| ≤ 1 / 2 ^ 18 →
      ((rayOrbit dim sectionMap logq label amount ∩ surface).Nonempty ↔ amount = angle logq label)

def ValueClose (dim : ℕ) (cut tolerance : ℝ) (angle height : Field ℝ) : Prop :=
  ∀ logq ∈ logZone dim cut, ∀ label ∈ labels, |angle logq label - height logq label| ≤ tolerance

def ScaledFirstClose (dim : ℕ) (cut tolerance : ℝ) (angle height : Field ℝ) : Prop :=
  ∀ logq ∈ logZone dim cut, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
    |derivAxis 0 angle logq label - derivAxis 0 height logq label| ≤ Real.exp logq * tolerance ∧
    |derivAxis 1 angle logq label - derivAxis 1 height logq label| ≤ tolerance

def Covered (dim : ℕ) (sectionMap : Field (Vec 4)) (surface : Set (Sphere (dim + 5)))
    (cut : ℝ) : Prop :=
  ∀ point ∈ surface, cut < ‖Round.nonaxial dim point.val‖ →
    point ∈ closure {target ∈ surface | ∃ logq ∈ logZone dim cut, ∃ label ∈ labels,
      ∃ amount : ℝ, |amount| ≤ 1 / 2 ^ 18 ∧ target ∈ rayOrbit dim sectionMap logq label amount}

end Cartan.FoldedOuterMeridian
