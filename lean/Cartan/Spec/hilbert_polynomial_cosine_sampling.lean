import Cartan.Defs
import Cartan.Lib.AxialPolynomialSampling

namespace Cartan.Spec

/-- For a real Hilbert-valued polynomial of degree at most m, samples forming an angular h-net bound its norm on the whole interval by the sample bound times sec(mh) when mh is less than pi/2. -/
def hilbert_polynomial_cosine_sampling : Prop :=
  ∀ (value : Type) [NormedAddCommGroup value] [InnerProductSpace ℝ value] [CompleteSpace value] (degree : ℕ) (coeff : Fin (degree + 1) → value) (angles : Finset ℝ) (mesh sampleBound : ℝ), Cartan.AxialSampling.angleNet angles mesh → (degree : ℝ) * mesh < Real.pi / 2 → (∀ angle ∈ angles, ‖Cartan.AxialSampling.polynomial coeff (Real.cos angle)‖ ≤ sampleBound) → ∀ point ∈ Set.Icc (-1 : ℝ) 1, ‖Cartan.AxialSampling.polynomial coeff point‖ ≤ sampleBound / Real.cos ((degree : ℝ) * mesh)

end Cartan.Spec
