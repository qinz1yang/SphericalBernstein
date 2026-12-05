import Cartan.Lib.AxialMeridianStretch
import Cartan.Lib.RoundTranslatedPatchCoordinates

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.AxialReflectedDefiningPair

open Cartan.Round Cartan.Axial Cartan.AxialMeridianStretch

theorem reflectedPair {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7}
    (reflected : Reflected surface normal) {point : Space 7} (member : point ∈ inSpace surface) :
    ∃ field : Space 7 → ℝ × ℝ, (∀ᶠ pos in 𝓝 point, ContDiffAt ℝ ∞ field pos) ∧
      (∀ᶠ pos in 𝓝 point, pos ∈ inSpace surface ↔ field pos = 0) ∧
      Function.Surjective (fderiv ℝ field point) ∧
      (axial point = 0 → ∀ᶠ pos in 𝓝 point, field (axisReflection pos) = field pos) := by
  obtain ⟨patch, atPoint⟩ := reflected.1 point member
  have normalAt := reflected.2.1.2 point patch atPoint
  by_cases hz : axial point = 0
  · have hp : axisReflection point = point := by
      apply meridian.injective
      rw [meridian_reflection, meridian_apply, hz]
      simp
    have hn := reflected.2.2.2 point member
    rw [hp] at hn
    have stable : MapsTo AxialMeridianStretch.reflection (inSpace surface) (inSpace surface) := by
      intro pos hm
      rw [reflection_eq, ← reflected.2.2.1]
      exact mem_image_of_mem _ hm
    obtain ⟨field, smooth, fiber, full, even⟩ := RoundTranslatedPatchCoordinates.invariantDefiningPair
      atPoint normalAt AxialMeridianStretch.reflection ((reflection_eq _).trans hp) ((reflection_eq _).trans hn.symm) stable
    refine ⟨field, smooth, fiber, full, fun _ => ?_⟩
    filter_upwards [even] with pos hpos
    rw [← AxialMeridianStretch.reflection_eq]
    exact hpos
  · obtain ⟨field, smooth, fiber, full, _⟩ := RoundTranslatedPatchCoordinates.invariantDefiningPair
      atPoint normalAt (ContinuousLinearMap.id ℝ _) rfl rfl (fun _ h => h)
    exact ⟨field, smooth, fiber, full, fun h => (hz h).elim⟩

end Cartan.AxialReflectedDefiningPair
