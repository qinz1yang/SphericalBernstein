import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- A symmetric form with a coercive mass shift and compact dense Hilbert embedding has a positive injective compact mass resolvent. Eigenmodes of that resolvent count strict negative planes of every mass shift, and matching counts across zero bound the unshifted weak inverse on the mass space. -/
def spectral_compact_mass_resolvent_minmax : Prop :=
  ∀ (Energy Mass : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] [CompleteSpace Energy] [NormedAddCommGroup Mass] [InnerProductSpace ℝ Mass] [CompleteSpace Mass] (inclusion : Energy →L[ℝ] Mass) (form : Energy →L[ℝ] Energy →L[ℝ] ℝ) (shift coercivity : ℝ), Function.Injective inclusion → DenseRange inclusion → IsCompactOperator inclusion → (∀ first second, form first second = form second first) → 0 < coercivity → (∀ state, coercivity * ‖state‖ ^ 2 ≤ form state state + shift * ‖inclusion state‖ ^ 2) → ∃ resolvent : Mass →L[ℝ] Mass, Cartan.Spectral.IsWeakMassResolvent inclusion form (-shift) resolvent ∧ IsCompactOperator resolvent ∧ IsSelfAdjoint resolvent ∧ Function.Injective resolvent ∧ (∀ load, 0 ≤ inner ℝ (resolvent load) load) ∧ (∀ cut : ℝ, FiniteDimensional ℝ (Cartan.Spectral.massModesBelow resolvent shift cut) ∧ ∀ count : ℕ, Cartan.Spectral.HasNegativePlane (fun state => form state state - cut * ‖inclusion state‖ ^ 2) count ↔ count ≤ Module.finrank ℝ (Cartan.Spectral.massModesBelow resolvent shift cut)) ∧ ∀ (gap : ℝ) (count : ℕ), 0 < gap → Cartan.Spectral.BracketsIndex count (fun state => form state state - gap * ‖inclusion state‖ ^ 2) (fun state => form state state + gap * ‖inclusion state‖ ^ 2) → ∃ inverse : Mass →L[ℝ] Mass, Cartan.Spectral.IsWeakMassResolvent inclusion form 0 inverse ∧ IsCompactOperator inverse ∧ ‖inverse‖ ≤ 1 / gap

end Cartan.Spec
