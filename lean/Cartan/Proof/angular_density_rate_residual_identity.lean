import Cartan.Spec.angular_density_rate_residual_identity
import Cartan.Lib.AngularResidualFluxField
import Cartan.Lib.AngularResidualIntegration

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualVelocity
open Cartan.AngularResidualChartRate Cartan.AngularResidualDensityJet Cartan.AngularResidualGramRate
open Cartan.AngularResidualSupport Cartan.AngularResidualFlux Cartan.AngularResidualFluxField

private def ambientRate (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (point : Space 7) :=
  let patch := Round.patchAt 5 (inSpace surface) point
  deriv (fun time => weightedElement scale (Angular.slice (movedChart normal patch.chart speed) time) patch.base) 0 /
    areaElement patch.chart patch.base

private def residual (scale : ℝ) (surface : Set (Cartan.Sphere 6)) (normal : Space 7 → Space 7)
    (speed : Space 7 → ℝ) (point : Space 7) :=
  ‖horizontal point‖ * ‖sliceProjection normal point‖ * force scale surface normal point * speed point *
    compactWeight scale (axial point) (axial (normal point)) / normalLength scale (axial (normal point)) ^ 2

private theorem residual_off_support {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7}
    {speed : Space 7 → ℝ} {point : Space 7} (member : point ∈ inSpace surface)
    (outside : point ∉ closure (Function.support speed ∩ inSpace surface)) (scale : ℝ) :
    residual scale surface normal speed point = 0 := by
  have zero : speed point = 0 := by
    by_contra nz; exact outside (subset_closure ⟨nz, member⟩)
  simp [residual, zero]

private theorem chosen_rate_law {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7}
    {speed : Space 7 → ℝ} {scale : ℝ} (scale_mem : scale ∈ Icc 0 1) (reflected : Reflected surface normal)
    (test : InteriorTest surface normal speed) {point : Space 7} (member : point ∈ inSpace surface) :
    ∃ patch : Patch 5 7, patch.At (inSpace surface) point ∧
      ambientRate scale surface normal speed point + residual scale surface normal speed point =
        chartTrace patch.chart (flux scale normal speed ∘ patch.chart) patch.base := by
  let patch := Round.patchAt 5 (inSpace surface) point
  have atPoint : patch.At (inSpace surface) point := AngularPatchDescent.chosen_at reflected.1 member
  obtain ⟨whereAt, domain, inside, param⟩ := atPoint
  have data : IsNormalChart (inSpace surface) normal patch.chart domain := ⟨param, fun _ hp => sphere_of_mem hp, reflected.2.1⟩
  refine ⟨patch, ⟨whereAt, domain, inside, param⟩, ?_⟩
  obtain ⟨site, onSurface, equal⟩ := member
  by_cases active : point ∈ closure (Function.support speed ∩ inSpace surface)
  · have support := test.2 site onSurface (equal ▸ active)
    have band : axial (patch.chart patch.base) ∈ Ioo 0 1 := whereAt ▸ equal ▸ support.1.2
    have projected : 0 < ‖sliceProjection normal (patch.chart patch.base)‖ := whereAt ▸ equal ▸ support.2
    let field := fun coord => angularVelocity normal (patch.chart coord) (speed (patch.chart coord))
    have localRate : ambientRate scale surface normal speed point =
        fixedHeightRate scale patch.chart field patch.base (normal (patch.chart patch.base)) :=
      densityRate_chart scale_mem data inside test.1 band projected
    have diff := (velocity_smooth data inside (data.contDiffAt_comp test.1 inside) band projected).differentiableAt (by simp)
    have trace := flux_trace scale_mem data inside band.1 diff (angularVelocity_horizontal normal _ _) (angularVelocity_radial normal _ _)
    have residual_eq : ⟪field patch.base, normal (patch.chart patch.base)⟫_ℝ *
        compactWeight scale (axial (patch.chart patch.base)) (axial (normal (patch.chart patch.base))) /
          normalLength scale (axial (normal (patch.chart patch.base))) ^ 2 * forceAt scale patch (normal (patch.chart patch.base)) =
        residual scale surface normal speed point := by
      dsimp only [field, residual, force]
      rw [angularVelocity_normal, whereAt]
      dsimp only [patch]; ring
    rw [localRate]
    change fixedHeightRate scale patch.chart field patch.base (normal (patch.chart patch.base)) + _ = _
    change fixedHeightRate scale patch.chart field patch.base (normal (patch.chart patch.base)) =
      chartTrace patch.chart (flux scale normal speed ∘ patch.chart) patch.base - _ at trace
    rw [trace, residual_eq, sub_add_cancel]
  · have leftZero : ambientRate scale surface normal speed point = 0 := by
      rw [← equal]; exact angularDensityRate_eq_zero reflected.1 onSurface (equal ▸ active) scale normal
    have rightZero := residual_off_support (equal ▸ (show site.val ∈ inSpace surface from ⟨site, onSurface, rfl⟩)) active scale (normal := normal)
    have germ : (flux scale normal speed ∘ patch.chart) =ᶠ[𝓝 patch.base] fun _ => (0 : Space 7) := by
      filter_upwards [vanishes_near (show (⟨patch.chart, patch.base⟩ : Patch 5 7).At (inSpace surface) point from
        ⟨whereAt, domain, inside, param⟩) active] with coord hz using flux_zero hz
    rw [leftZero, rightZero, zero_add]
    simp [chartTrace, first, germ.fderiv_eq, Matrix.trace, Matrix.mul_apply]

set_option maxHeartbeats 900000 in
theorem angular_density_rate_residual_identity : Cartan.Spec.angular_density_rate_residual_identity := by
  intro scale scale_mem surface normal compact reflected speed test
  let left := ambientRate scale surface normal speed
  let right := residual scale surface normal speed
  have full := AngularResidualIntegration.chart_integrals_cancel (surface := surface) (normal := normal)
    (flux := flux scale normal speed) compact reflected.1 reflected.2.1 (flux_smooth scale_mem reflected test)
    (fun _ hm => flux_orthogonal reflected hm scale speed) left right (fun _ hm => chosen_rate_law scale_mem reflected test hm)
  have subset : Axial.interior surface ⊆ surface := fun _ hm => hm.1
  have off (site : Cartan.Sphere 6) (inside : site ∈ surface \ Axial.interior surface) :
      site.val ∉ closure (Function.support speed ∩ inSpace surface) := fun active => inside.2 (test.2 site inside.1 active).1
  have restrictLeft := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μH[5]) (f := fun site : Cartan.Sphere 6 => left site.val)
    compact.isClosed.measurableSet subset (fun site inside => angularDensityRate_eq_zero (speed := speed) (point := site) reflected.1 inside.1 (off site inside) scale normal)
  have restrictRight := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μH[5]) (f := fun site : Cartan.Sphere 6 => right site.val)
    compact.isClosed.measurableSet subset (fun site inside => residual_off_support (normal := normal) (speed := speed)
      (surface := surface) (point := site.val) ⟨site, inside.1, rfl⟩ (off site inside) scale)
  change (∫ site in Axial.interior surface, left site.val ∂μH[5]) = -∫ site in Axial.interior surface, right site.val ∂μH[5]
  rwa [← restrictLeft, ← restrictRight]

end Cartan.Proof
