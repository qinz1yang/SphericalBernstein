import Cartan.Lib.RoundAxialCoordinates

noncomputable section

open scoped ContDiff
open Set

namespace Cartan.Polar

open Cartan.Round

def sectionPoint (dim : ℕ) (coord : Space 4) : Space (dim + 6) :=
  join (WithLp.toLp 2 (fun index : Fin dim => if index.val = 0 then coord 2 else 0))
    (!₂[coord 0, coord 1, 0, 0, 0, coord 3] : Space 6)

def eigenvalues (coord : Space 4) : Fin 3 → ℝ :=
  let diagonal := coord 0 / Real.sqrt 2
  let axialPart := coord 1 / Real.sqrt 6
  ![axialPart + diagonal, axialPart - diagonal, -2 * axialPart]

def chamber (coord : Space 4) : Prop := Antitone (eigenvalues coord) ∧ 0 ≤ coord 2

def reorder (coord : Space 4) (perm : Equiv.Perm (Fin 3)) (sign : ℝ) : Space 4 :=
  let values := eigenvalues coord ∘ perm
  !₂[(values 0 - values 1) / Real.sqrt 2, (values 0 + values 1 - 2 * values 2) / Real.sqrt 6,
     sign * coord 2, coord 3]

def signedReflection (coord : Space 4) : Space 4 :=
  let reversed := reorder coord (Equiv.swap 0 2) 1
  !₂[-reversed 0, -reversed 1, reversed 2, -reversed 3]

def reflectVector (dim : ℕ) (vector : Space (dim + 6)) : Space (dim + 6) :=
  WithLp.toLp 2 (fun index => if index.val < dim then vector index else -vector index)

def SameOrbit (dim : ℕ) (point target : Space (dim + 6)) : Prop :=
  ∃ rotation orthogonal, Cartan.act rotation orthogonal point = target

def Invariant (dim : ℕ) (surface : Set (Cartan.Sphere (dim + 5))) : Prop :=
  ∀ rotation orthogonal, Cartan.act rotation orthogonal '' inSpace surface = inSpace surface

def EquivariantExtension (dim : ℕ) (restricted : Space 4 → ℝ) : Prop :=
  ∃ field : Space (dim + 6) → ℝ, ContDiff ℝ ∞ field ∧
    (∀ rotation orthogonal point, field (Cartan.act rotation orthogonal point) = field point) ∧
    ∀ coord, field (sectionPoint dim coord) = restricted coord

def WallSymmetries (restricted : Space 4 → ℝ) : Prop :=
  ∀ coord perm sign, (sign = 1 ∨ sign = -1) → restricted (reorder coord perm sign) = restricted coord

def EvenRadialExtension (dim : ℕ) : Prop :=
  ∀ (aux : ℕ) (field : ℝ × Space aux → ℝ), ContDiff ℝ ∞ field →
    (∀ radius base, field (-radius, base) = field (radius, base)) →
    ContDiff ℝ ∞ (fun point : Space dim × Space aux => field (‖point.1‖, point.2))

end Cartan.Polar
