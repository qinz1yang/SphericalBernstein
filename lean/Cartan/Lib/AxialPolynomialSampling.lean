import Mathlib

noncomputable section

open MeasureTheory

namespace Cartan.AxialSampling

def angleNet (angles : Finset ℝ) (mesh : ℝ) : Prop :=
  0 ≤ mesh ∧ (∀ angle ∈ angles, angle ∈ Set.Icc 0 Real.pi) ∧
    ∀ point ∈ Set.Icc 0 Real.pi, ∃ angle ∈ angles, |point - angle| ≤ mesh

def polynomial {space : Type*} [AddCommMonoid space] [Module ℝ space] {degree : ℕ}
    (coeff : Fin (degree + 1) → space) (point : ℝ) : space :=
  ∑ index : Fin (degree + 1), point ^ (index : ℕ) • coeff index

def approximates {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {degree : ℕ} (coeff : Fin (degree + 1) → space) (target : ℝ → space) (error : ℝ) : Prop :=
  ∀ point ∈ Set.Icc (-1 : ℝ) 1, ‖target point - polynomial coeff point‖ ≤ error

def joukowski (point : ℂ) : ℂ := (point + point⁻¹) / 2

def ellipseBound {space : Type*} [NormedAddCommGroup space] [NormedSpace ℂ space]
    (extension : ℂ → space) (radius bound : ℝ) : Prop :=
  1 < radius ∧ 0 ≤ bound ∧ ∃ domain : Set ℂ, IsOpen domain ∧
    (∀ point : ℂ, radius⁻¹ ≤ ‖point‖ → ‖point‖ ≤ radius → joukowski point ∈ domain) ∧
    DifferentiableOn ℂ extension domain ∧
    ∀ point : ℂ, ‖point‖ = radius → ‖extension (joukowski point)‖ ≤ bound

def integralNorm {sample value : Type*} [MeasurableSpace sample] [NormedAddCommGroup value]
    (measure : Measure sample) (forcing : ℝ → sample → value) (density : ℝ → sample → ℝ)
    (point : ℝ) : ℝ := Real.sqrt (∫ site, ‖forcing point site‖ ^ 2 * density point site ∂measure)

structure DensityComparison {sample value : Type*} [MeasurableSpace sample]
    [NormedAddCommGroup value] [InnerProductSpace ℝ value] (measure : Measure sample)
    (forcing : ℝ → sample → value) (density : ℝ → sample → ℝ) (envelope : sample → ℝ)
    (weighted : ℝ → Lp value 2 measure) (angles : Finset ℝ) (factor : ℝ) : Prop where
  factor_nonneg : 0 ≤ factor
  representative : ∀ point ∈ Set.Icc (-1 : ℝ) 1,
    ∀ᵐ site ∂measure, weighted point site = envelope site • forcing point site
  measurable : ∀ point ∈ Set.Icc (-1 : ℝ) 1,
    AEStronglyMeasurable (fun site => ‖forcing point site‖ ^ 2 * density point site) measure
  upper : ∀ point ∈ Set.Icc (-1 : ℝ) 1, ∀ᵐ site ∂measure,
    0 ≤ density point site ∧ density point site ≤ envelope site ^ 2
  lower : ∀ angle ∈ angles, ∀ᵐ site ∂measure,
    envelope site ^ 2 ≤ factor ^ 2 * density (Real.cos angle) site

end Cartan.AxialSampling
