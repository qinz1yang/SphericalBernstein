import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section

namespace Cartan.Spectral

variable {Space : Type*} [AddCommGroup Space] [Module ℝ Space]

def HasNegativePlane (value : Space → ℝ) (count : ℕ) : Prop :=
  ∃ plane : Submodule ℝ Space, FiniteDimensional ℝ plane ∧ Module.finrank ℝ plane = count ∧
    ∀ vector ∈ plane, vector ≠ 0 → value vector < 0

def IndexAtMost (value : Space → ℝ) (count : ℕ) : Prop :=
  ¬ HasNegativePlane value (count + 1)

def BracketsIndex (count : ℕ) (lower upper : Space → ℝ) : Prop :=
  IndexAtMost lower count ∧ HasNegativePlane upper count

def matrixValue {size : ℕ} (matrix : Matrix (Fin size) (Fin size) ℝ)
    (coordinates : Fin size → ℝ) : ℝ :=
  dotProduct coordinates (matrix.mulVec coordinates)

variable {Energy Mass : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass]

def shiftedValue (operator : Energy →L[ℝ] Energy) (cut : ℝ) (vector : Energy) : ℝ :=
  inner ℝ (operator vector) vector - cut * ‖vector‖ ^ 2

def IsBelowProjection [CompleteSpace Energy] (operator : Energy →L[ℝ] Energy) (cut : ℝ)
    (proj : Energy →L[ℝ] Energy) : Prop :=
  IsStarProjection proj ∧ Commute operator proj ∧
    (∀ vector, proj vector = vector → vector ≠ 0 → shiftedValue operator cut vector < 0) ∧
    (∀ vector, proj vector = 0 → 0 ≤ shiftedValue operator cut vector)

def IsWeakMassResolvent (inclusion : Energy →L[ℝ] Mass)
    (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (point : ℝ) (resolvent : Mass →L[ℝ] Mass) : Prop :=
  ∃ solve : Mass →L[ℝ] Energy, resolvent = inclusion.comp solve ∧
    ∀ load test, form (solve load) test - point * inner ℝ (inclusion (solve load)) (inclusion test) =
      inner ℝ load (inclusion test)

def massModesBelow (resolvent : Mass →L[ℝ] Mass) (shift cut : ℝ) : Submodule ℝ Mass :=
  ⨆ eigenvalue : {value : ℝ // 0 < value ∧ value⁻¹ - shift < cut},
    Module.End.eigenspace resolvent.toLinearMap eigenvalue.val

end Cartan.Spectral
