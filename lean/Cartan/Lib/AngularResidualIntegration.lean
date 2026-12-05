import Cartan.Lib.AngularResidualGramRate
import Cartan.Lib.RoundExtension
import Cartan.Lib.RoundMeanVector

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.AngularResidualIntegration

open Cartan.Round Cartan.RoundVar Cartan.AngularResidualGramRate
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

private theorem integral_cancel {Base : Type*} [MeasurableSpace Base] {measure : Measure Base}
    {left right divergence : Base → ℝ} (eqn : ∀ site, left site + right site = divergence site)
    (integrable : Integrable divergence measure) (zero : ∫ site, divergence site ∂measure = 0) :
    ∫ site, left site ∂measure = -∫ site, right site ∂measure := by
  have eqFun : left + right = divergence := funext eqn
  rw [← eqFun] at integrable zero
  by_cases finite : Integrable left measure
  · have other : Integrable right measure := by simpa using integrable.sub finite
    change ∫ site, left site + right site ∂measure = 0 at zero
    rw [integral_add finite other] at zero; linarith
  · have other : ¬Integrable right measure := fun hr => finite (by simpa using integrable.sub hr)
    rw [integral_undef finite, integral_undef other, neg_zero]

theorem chart_integrals_cancel {surface : Set (Cartan.Sphere 6)} {normal flux : Space 7 → Space 7}
    (compact : IsCompact surface) (regular : Regular 5 (inSpace surface)) (unit : UnitNormal 5 (inSpace surface) normal)
    (smooth : SmoothAlong 5 (inSpace surface) flux)
    (tangent : ∀ pos ∈ inSpace surface, ⟪flux pos, pos⟫_ℝ = 0 ∧ ⟪flux pos, normal pos⟫_ℝ = 0)
    (left right : Space 7 → ℝ) (law : ∀ pos ∈ inSpace surface, ∃ patch : Patch 5 7,
      patch.At (inSpace surface) pos ∧ left pos + right pos = chartTrace patch.chart (flux ∘ patch.chart) patch.base) :
    (∫ pos in surface, left pos.val ∂μH[5]) = -∫ pos in surface, right pos.val ∂μH[5] := by
  let carrier := inSpace surface
  have compactCarrier : IsCompact carrier := compact.image continuous_subtype_val
  obtain ⟨extension, extSmooth, _, extEqual⟩ := exists_global_extension compactCarrier regular (le_refl 1) smooth
  have model := isEuclideanSubmanifold_mono (regular_isEuclideanSubmanifold compactCarrier regular) (by norm_num : 1 ≤ (2 : ℕ∞)) le_top
  obtain ⟨integrable, _, integrated⟩ := submanifold_divergence_identity_compact 5 7 carrier univ extension model
    extSmooth isClosed_univ (by simp) (by simpa using compactCarrier)
  have meanZero (site : carrier) : ⟪extension site.val, meanCurvature carrier site.val site.property⟫_ℝ = 0 := by
    rcases site with ⟨pos, member⟩
    obtain ⟨⟨chart, base⟩, atPoint, dom, inside, param⟩ := regular pos member
    change chart base = pos at atPoint; subst pos
    have normAt := unit.2 _ _ (chart_patchAt param inside)
    change ⟪extension (chart base), meanCurvature carrier (chart base) member⟫_ℝ = 0
    rw [extEqual _ member, meanCurvature_chart (fun _ hm => norm_of_mem_inSpace hm) compactCarrier param inside member normAt,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, (tangent _ member).1, (tangent _ member).2]
    ring
  rw [show (fun site : carrier => ⟪extension site.val, meanCurvature carrier site.val site.property⟫_ℝ) = fun _ => 0 from funext meanZero,
    integral_zero, neg_zero] at integrated
  have sumLaw (site : carrier) : left site.val + right site.val = tangentialDivergence carrier extension site.val site.property := by
    rcases site with ⟨pos, member⟩
    obtain ⟨⟨chart, base⟩, ⟨atPoint, dom, inside, param⟩, localLaw⟩ := law pos member
    change chart base = pos at atPoint; subst pos
    change left (chart base) + right (chart base) = tangentialDivergence carrier extension (chart base) member
    rw [localLaw, tangentialDivergence_chart compactCarrier param inside member]
    have agree : ∀ᶠ coord in 𝓝 base, extension (chart coord) = (flux ∘ chart) coord := by
      filter_upwards [param.1.mem_nhds inside] with coord hc using extEqual _ (chart_mem param hc)
    simp only [chartTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, first,
      fderiv_ambient_chart param inside (extSmooth.differentiable (by simp) _) agree, real_inner_comm (fderiv ℝ chart base _)]
  have cancellation := integral_cancel sumLaw integrable integrated
  rw [integral_subtype_eq_setIntegral compactCarrier.measurableSet 5 left,
    integral_subtype_eq_setIntegral compactCarrier.measurableSet 5 right, setIntegral_muHE_eq, setIntegral_muHE_eq] at cancellation
  rw [setIntegral_sphere_eq 6 5 (by norm_num) surface left, setIntegral_sphere_eq 6 5 (by norm_num) surface right]
  change (∫ pos in carrier, left pos ∂μH[5]) = -∫ pos in carrier, right pos ∂μH[5]
  apply (mul_left_cancel₀ (hFactor_pos 5).ne')
  simpa only [mul_neg, Nat.cast_ofNat] using cancellation

end Cartan.AngularResidualIntegration
