import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- A finite lower comparison through face data on a dense test subspace bounds the index on the whole energy space. A negated finite comparison on conforming trial functions gives the complementary lower index bound. -/
def spectral_dense_face_and_trial_comparisons : Prop :=
  ∀ (Energy : Type) [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy] (operator : Energy →L[ℝ] Energy), (∀ (core : Submodule ℝ Energy) (size count : ℕ) (cut : ℝ) (face : core →ₗ[ℝ] (Fin size → ℝ)) (matrix : Matrix (Fin size) (Fin size) ℝ), Dense (core : Set Energy) → (∀ test : core, Cartan.Spectral.matrixValue matrix (face test) ≤ Cartan.Spectral.shiftedValue operator cut (test : Energy)) → Cartan.Spectral.IndexAtMost (Cartan.Spectral.matrixValue matrix) count → Cartan.Spectral.IndexAtMost (Cartan.Spectral.shiftedValue operator cut) count) ∧ (∀ (size count : ℕ) (cut : ℝ) (trial : (Fin size → ℝ) →ₗ[ℝ] Energy) (matrix : Matrix (Fin size) (Fin size) ℝ), (∀ coeff, Cartan.Spectral.shiftedValue operator cut (trial coeff) ≤ -Cartan.Spectral.matrixValue matrix coeff) → Cartan.Spectral.HasNegativePlane (fun coeff => -Cartan.Spectral.matrixValue matrix coeff) count → Cartan.Spectral.HasNegativePlane (Cartan.Spectral.shiftedValue operator cut) count)

end Cartan.Spec
