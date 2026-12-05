import Cartan.Lib.AngularResidualFlux
import Cartan.Lib.AngularResidualSupport
import Cartan.Lib.RoundPatchFieldExtension

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.AngularResidualFluxField

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualCurvature Cartan.AngularResidualFlux
open Cartan.AngularResidualChartRate Cartan.AngularResidualWeight Cartan.AngularResidualVelocity
open Cartan.AngularChartWeightSmooth

def flux (scale : ℝ) (normal : Space 7 → Space 7) (speed : Space 7 → ℝ) (pos : Space 7) :=
  fluxVector scale normal pos (angularVelocity normal pos (speed pos))

theorem flux_zero {scale : ℝ} {normal : Space 7 → Space 7} {speed : Space 7 → ℝ} {pos : Space 7}
    (zero : speed pos = 0) : flux scale normal speed pos = 0 := by
  simp [flux, fluxVector, angularVelocity, zero]

theorem radialFactor_smooth {height scale : ℝ} (scale_mem : scale ∈ Icc 0 1) (positive : 0 < height) :
    ContDiffAt ℝ ∞ (radialFactor scale) height := by
  have base_eq : 1 + scale * (height⁻¹ ^ 2 - 1) = (scale + (1 - scale) * height ^ 2) / height ^ 2 := by
    field_simp [positive.ne']; ring
  have base_pos := base_eq ▸ div_pos (radialDenominator_pos scale_mem positive) (sq_pos_of_pos positive)
  unfold radialFactor compactWeight
  by_cases zero : scale = 0
  · simp only [zero, ite_true]; fun_prop (disch := exact positive.ne')
  · simp only [if_neg zero]; fun_prop (disch := first | exact positive.ne' | exact base_pos.ne' | exact base_pos)

theorem vanishes_near {carrier : Set (Space 7)} {chart : Space 5 → Space 7} {base : Space 5}
    {speed : Space 7 → ℝ} {pos : Space 7} (valid : (⟨chart, base⟩ : Patch 5 7).At carrier pos)
    (outside : pos ∉ closure (Function.support speed ∩ carrier)) : ∀ᶠ coord in 𝓝 base, speed (chart coord) = 0 := by
  have near : ∀ᶠ point in 𝓝[carrier] pos, speed point = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with point hp hmem
    by_contra nonzero; exact hp (subset_closure ⟨nonzero, hmem⟩)
  rw [← Cartan.PatchFieldExtension.map_chart_nhds valid] at near
  exact near

variable {carrier : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7} {domain : Set (Space 5)}
  {base : Space 5} {speed : Space 7 → ℝ}

theorem velocity_smooth (data : IsNormalChart carrier normal chart domain) (inside : base ∈ domain)
    (test : ContDiffAt ℝ ∞ (speed ∘ chart) base) (band : axial (chart base) ∈ Ioo 0 1)
    (active : 0 < ‖sliceProjection normal (chart base)‖) :
    ContDiffAt ℝ ∞ (fun coord => angularVelocity normal (chart coord) (speed (chart coord))) base := by
  have horiz := smooth_horizontal (data.contDiffAt_X inside)
  have radius := horiz.norm ℝ (horizontal_ne_zero_of_interior (data.norm_X inside) band)
  have angle := (radius.inv (norm_ne_zero_iff.mpr (horizontal_ne_zero_of_interior (data.norm_X inside) band))).smul horiz
  have normHoriz := smooth_horizontal (data.contDiffAt_N inside)
  have projection : ContDiffAt ℝ ∞ (fun coord => sliceProjection normal (chart coord)) base :=
    normHoriz.sub ((normHoriz.inner ℝ angle).smul angle)
  exact (((test.mul radius).div (projection.norm ℝ (norm_pos_iff.mp active)) active.ne').smul
    (smooth_append projection (contDiffAt_const (c := (0 : ℝ)))))

theorem flux_smooth {surface : Set (Cartan.Sphere 6)} {scale : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (reflected : Reflected surface normal) (test : InteriorTest surface normal speed) :
    SmoothAlong 5 (inSpace surface) (flux scale normal speed) := by
  rintro pos ⟨chart, base⟩ valid
  by_cases active : pos ∈ closure (Function.support speed ∩ inSpace surface)
  · obtain ⟨eqn, domain, inside, param⟩ := valid
    change chart base = pos at eqn; subst pos
    have data : IsNormalChart (inSpace surface) normal chart domain := ⟨param, fun _ hp => sphere_of_mem hp, reflected.2.1⟩
    obtain ⟨site, member, eqn⟩ := data.mem inside
    have support := test.2 site member (eqn ▸ active)
    have band : axial (chart base) ∈ Ioo 0 1 := eqn ▸ support.1.2
    have slicePos : 0 < ‖sliceProjection normal (chart base)‖ := eqn ▸ support.2
    have vel := velocity_smooth data inside (data.contDiffAt_comp test.1 inside) band slicePos
    have normSmooth := data.contDiffAt_N inside
    have center := data.contDiffAt_X inside
    have height := smooth_axial center
    have component := smooth_axial normSmooth
    have normalSpeed := vel.inner ℝ normSmooth
    have projected := (contDiffAt_const (c := pole)).sub (height.smul center) |>.sub (component.smul normSmooth)
    have radicand : ContDiffAt ℝ ∞ (fun coord => 1 - (1 - scale) * axial (normal (chart coord)) ^ 2) base :=
      contDiffAt_const.sub (contDiffAt_const.mul (component.pow 2))
    have valid := weightInterior scale_mem data inside band.1
    have length := radicand.sqrt valid.ne'
    have slope := ((contDiffAt_const (c := -(1 - scale))).mul component).div length (Real.sqrt_pos.mpr valid).ne'
    have weight := (radialFactor_smooth scale_mem band.1).comp base height
    simp only [Function.comp_def, flux, fluxVector, compactWeight_factor, heightTangent_eq]
    exact ((weight.mul length).smul (vel.sub (normalSpeed.smul normSmooth))).sub
      (((normalSpeed.mul weight).mul (show ContDiffAt ℝ ∞ (fun coord => lengthSlope scale (axial (normal (chart coord)))) base from slope)).smul projected)
  · apply (contDiffAt_const (c := (0 : Space 7))).congr_of_eventuallyEq
    filter_upwards [vanishes_near valid active] with coord hz using flux_zero hz

theorem flux_orthogonal {surface : Set (Cartan.Sphere 6)} (reflected : Reflected surface normal)
    {pos : Space 7} (member : pos ∈ inSpace surface) (scale : ℝ) (speed : Space 7 → ℝ) :
    ⟪flux scale normal speed pos, pos⟫_ℝ = 0 ∧ ⟪flux scale normal speed pos, normal pos⟫_ℝ = 0 := by
  obtain ⟨⟨chart, base⟩, equal, domain, inside, param⟩ := reflected.1 pos member
  change chart base = pos at equal; subst pos
  have data : IsNormalChart (inSpace surface) normal chart domain := ⟨param, fun _ hp => sphere_of_mem hp, reflected.2.1⟩
  simp only [flux, fluxVector, heightTangent_eq, inner_sub_left, real_inner_smul_left, angularVelocity_radial,
    pole_inner, data.inner_X_X inside, data.inner_N_N inside, data.inner_X_N inside,
    (real_inner_comm _ _).trans (data.inner_X_N inside), mul_one, mul_zero, sub_zero, sub_self, and_self]

end Cartan.AngularResidualFluxField
