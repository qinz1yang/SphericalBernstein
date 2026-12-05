import Cartan.Defs
import Cartan.Lib.SpectralFormIndex

namespace Cartan.Spec

/-- The two shifted comparisons and diagonal perturbation imply a mass bound for any vector whose pairing with the perturbed form has bounded mass dual norm. The estimate holds on a real vector space and for any common index. -/
def spectral_two_sided_mass_gap_of_form_comparisons : Prop :=
  ∀ (Space : Type) [AddCommGroup Space] [Module ℝ Space] (count : ℕ) (gradient potential : Space → ℝ) (mass form : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ), (∀ v, 0 ≤ mass v v) → (∀ left right, form left right = form right left) → Cartan.Spectral.IndexAtMost (fun v => gradient v - (257 / 255) * potential v - 2 * mass v v) count → Cartan.Spectral.HasNegativePlane (fun v => gradient v - (255 / 257) * potential v + 2 * mass v v) count → (∀ v, |form v v - (gradient v - potential v)| ≤ (gradient v + potential v) / 256) → ∀ (height : Space) (loadBound : ℝ), 0 ≤ loadBound → (∀ test, |form height test| ≤ loadBound * Real.sqrt (mass test test)) → Real.sqrt (mass height height) ≤ (128 / 255) * loadBound

end Cartan.Spec
