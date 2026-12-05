import Cartan.Defs
import Cartan.Spec.hilbert_polynomial_cosine_sampling
import Cartan.Lib.AxialPolynomialSampling

namespace Cartan.Spec

/-- Cosine sampling bounds the square root of a varying-density integral using a fixed weighted L² polynomial approximation. A bounded holomorphic extension to a neighborhood of the closed Bernstein ellipse of radius r gives a degree-m approximation with error at most 2M divided by r^m(r−1). -/
def squared_integral_sampling_and_ellipse_error : Prop :=
  Cartan.Spec.hilbert_polynomial_cosine_sampling → (∀ (site value : Type) [MeasurableSpace site] [NormedAddCommGroup value] [InnerProductSpace ℝ value] [CompleteSpace value] (measure : MeasureTheory.Measure site) (forcing : ℝ → site → value) (density : ℝ → site → ℝ) (envelope : site → ℝ) (weighted : ℝ → MeasureTheory.Lp value 2 measure) (angles : Finset ℝ) (degree : ℕ) (coeff : Fin (degree + 1) → MeasureTheory.Lp value 2 measure) (mesh factor error sampleBound : ℝ), Cartan.AxialSampling.angleNet angles mesh → (degree : ℝ) * mesh < Real.pi / 2 → Cartan.AxialSampling.DensityComparison measure forcing density envelope weighted angles factor → Cartan.AxialSampling.approximates coeff weighted error → (∀ angle ∈ angles, Cartan.AxialSampling.integralNorm measure forcing density (Real.cos angle) ≤ sampleBound) → ∀ point ∈ Set.Icc (-1 : ℝ) 1, Cartan.AxialSampling.integralNorm measure forcing density point ≤ factor * sampleBound / Real.cos ((degree : ℝ) * mesh) + (1 + 1 / Real.cos ((degree : ℝ) * mesh)) * error) ∧ (∀ (realSpace complexSpace : Type) [NormedAddCommGroup realSpace] [NormedSpace ℝ realSpace] [NormedAddCommGroup complexSpace] [NormedSpace ℂ complexSpace] [CompleteSpace complexSpace] [NormedSpace ℝ complexSpace] [IsScalarTower ℝ ℂ complexSpace] (projection : complexSpace →L[ℝ] realSpace) (extension : ℂ → complexSpace) (degree : ℕ) (radius bound : ℝ), ‖projection‖ ≤ 1 → Cartan.AxialSampling.ellipseBound extension radius bound → ∃ coeff : Fin (degree + 1) → realSpace, Cartan.AxialSampling.approximates coeff (fun point : ℝ => projection (extension (point : ℂ))) (2 * bound / (radius ^ degree * (radius - 1))))

end Cartan.Spec
