import Cartan.Lib.FoldedForceJetCalculus
import Cartan.Lib.FoldedForceTraceTransport

noncomputable section

namespace Cartan.FoldedForceNormalizedLink

open Function Filter Topology FoldedForceRayAlgebra FoldedForceJetCalculus FoldedForceTraceTransport
open scoped InnerProductSpace

local notation "jetArea" => FoldedForceTraceTransport.area

def lengthField (scale : ℝ) (field : Field (Vec 4)) : Field ℝ := fun beta label =>
  ‖axialStretch scale⁻¹ (field beta label)‖

def link (scale : ℝ) (field : Field (Vec 4)) : Field (Vec 4) := fun beta label =>
  direction (axialStretch scale⁻¹ (field beta label))

theorem link_data {field : Field (Vec 4)} {site : ℝ × ℝ} {scale : ℝ} (hs : 0 < scale)
    (reg : ContDiffAt ℝ 2 (uncurry field) site) (nz : axialStretch scale⁻¹ (field site.1 site.2) ≠ 0) :
    let physical := link scale field
    let length := lengthField scale field
    Nonempty (Gauge (jetAt field site.1 site.2) (jetAt physical site.1 site.2) scale (length site.1 site.2)) ∧
      ‖physical site.1 site.2‖ = 1 ∧
      ∀ idx, ⟪physical site.1 site.2,derivAxis idx physical site.1 site.2⟫_ℝ = 0 := by
  intro physical length
  have stretched : ContDiffAt ℝ 2 (fun pos : ℝ × ℝ => axialStretch scale⁻¹ (field pos.1 pos.2)) site :=
    (stretchLinear scale⁻¹).contDiff.contDiffAt.comp site reg
  have hl : ContDiffAt ℝ 2 (uncurry length) site := stretched.norm ℝ nz
  have hp : ContDiffAt ℝ 2 (uncurry physical) site := (hl.inv (norm_ne_zero_iff.mpr nz)).smul stretched
  have near : ∀ᶠ pos : ℝ × ℝ in 𝓝 site, ‖physical pos.1 pos.2‖ = 1 := by
    filter_upwards [stretched.continuousAt.eventually_ne nz] with pos hpos
    exact norm_smul_inv_norm (𝕜 := ℝ) hpos
  refine ⟨?_, near.self_of_nhds, sphere_perps (hp.differentiableAt (by decide)) near⟩
  let product := fun beta label => length beta label • physical beta label
  have prune : field = fun beta label => stretchLinear scale (product beta label) := inverse_fields hs field
  have hg : ContDiffAt ℝ 2 (uncurry product) site := hl.smul hp
  refine ⟨⟨fun idx => derivAxis idx length site.1 site.2, fun idx jdx => derivAxis idx (derivAxis jdx length) site.1 site.2,
    congrFun (congrFun prune site.1) site.2, ?_, ?_⟩⟩
  · intro idx
    change derivAxis idx field site.1 site.2 = _
    calc
      _ = derivAxis idx (fun beta label => stretchLinear scale (product beta label)) site.1 site.2 :=
        congrArg (fun src => derivAxis idx src site.1 site.2) prune
      _ = stretchLinear scale (derivAxis idx product site.1 site.2) := axis_map _ (hg.differentiableAt (by decide)) _
      _ = _ := congrArg (stretchLinear scale) (axis_smul (hl.differentiableAt (by decide)) (hp.differentiableAt (by decide)) idx)
  · intro idx jdx
    change derivAxis idx (derivAxis jdx field) site.1 site.2 = _
    calc
      _ = derivAxis idx (derivAxis jdx (fun beta label => stretchLinear scale (product beta label))) site.1 site.2 :=
        congrArg (fun src => derivAxis idx (derivAxis jdx src) site.1 site.2) prune
      _ = stretchLinear scale (derivAxis idx (derivAxis jdx product) site.1 site.2) := axes_map _ hg _ _
      _ = _ := congrArg (stretchLinear scale) (axes_smul hl hp idx jdx)

theorem radius_scale {raw phys : Jet} {scale length : ℝ} (gauge : Gauge raw phys scale length)
    (positive : 0 < length) (hr : ‖raw.point‖ = 1) (hp : ‖phys.point‖ = 1) :
    √(1 - raw.point 2 ^ 2) = length * √(1 - phys.point 2 ^ 2) := by
  have rs := FoldedSlice.norm4_sq raw.point
  have ps := FoldedSlice.norm4_sq phys.point
  rw [hr, one_pow, gauge.pointEq] at rs
  rw [hp, one_pow] at ps
  rw [gauge.pointEq]
  have eq : 1 - (axialStretch scale (length • phys.point) 2)^2 = length^2 * (1 - phys.point 2^2) := by
    simp [axialStretch, FoldedMeridianUndilation.stretch, PiLp.smul_apply] at rs ⊢
    linear_combination rs - length^2 * ps
  rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq positive.le]

theorem blade_direction (jet : Jet) {radius : ℝ} (hr : 0 < radius) : direction (blade jet radius) = direction (jetArea jet) := by
  have eq : blade jet radius = radius⁻¹ • jetArea jet := by
    ext idx
    fin_cases idx <;> simp [blade, scaled, divisor, FoldedForceTraceTransport.area, FoldedMeridianCofactor.area_entries, PiLp.smul_apply] <;> ring
  rw [eq, direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), smul_smul, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  rfl

theorem normal_factor {raw phys : Jet} {scale length radius : ℝ} (gauge : Gauge raw phys scale length)
    (hs : 0 < scale) (hl : 0 < length) (hr : 0 < radius) (hn : jetArea phys ≠ 0) :
    mass (scale^2) (blade raw radius) ≠ 0 ∧
    √(1 - (1-scale^2) * (direction (jetArea raw) 2)^2) = factor scale length radius * ‖jetArea phys‖ / ‖blade raw radius‖ := by
  let normal := blade raw radius
  have fm : 0 < factor scale length radius := by unfold factor; positivity
  have hp := norm_pos_iff.mpr hn
  have massEq : mass (scale^2) normal = (factor scale length radius)^2 * ‖jetArea phys‖^2 := by
    rw [show normal = _ from normal_transform gauge hs radius, mass_stretch scale _ hs]
  have hm : 0 < mass (scale^2) normal := massEq.symm ▸ mul_pos (sq_pos_of_pos fm) (sq_pos_of_pos hp)
  have hnz : normal ≠ 0 := by rintro he; simp [he, mass] at hm
  have hnorm := norm_pos_iff.mpr hnz
  have eq : mass (scale^2) normal = ‖normal‖^2 - (1-scale^2)*normal 2^2 := by
    simp [mass, FoldedSlice.norm4_sq, Fin.sum_univ_four]; ring
  have sq : 1 - (1-scale^2) * (direction normal 2)^2 = mass (scale^2) normal / ‖normal‖^2 := by
    change 1 - (1-scale^2)*(‖normal‖⁻¹ * normal 2)^2 = _
    rw [eq]; field_simp [hnorm.ne']
  refine ⟨hm.ne', ?_⟩
  rw [← blade_direction raw hr, sq, Real.sqrt_div hm.le, massEq, ← mul_pow,
    Real.sqrt_sq (mul_pos fm hp).le, Real.sqrt_sq (norm_nonneg _)]

theorem converted_trace (dim : ℕ) (field : Field (Vec 4)) (beta label : ℝ) {param : ℝ}
    (hp : 0 < param) (dimEq : (dim-1 : ℕ) * param = 3) (unit : ‖field beta label‖ = 1)
    (reg : ContDiffAt ℝ 2 (uncurry field) (beta,label)) (hr : 0 < Real.sin beta) :
    let points := Folded.dilatedSection param field
    let raw := jetAt field beta label
    let normSq := mass param (blade raw (Real.sin beta))
    (physicalGeometry dim points beta label).trace = 0 ∨ normSq ≠ 0 ∧
    √(1 - points beta label 2 ^ 2) * (physicalGeometry dim points beta label).trace =
      √(1 - field beta label 2 ^ 2) / √(1 - (1 - param) * (compactNormal field beta label 2)^2) *
      rayTrace raw param (Real.sin beta) := by
  intro points raw normSq
  let scale := √param
  let length := lengthField scale field beta label
  let phys := jetAt points beta label
  let radius := Real.sin beta
  have hs : 0 < scale := Real.sqrt_pos.mpr hp
  have hs2 : scale^2 = param := Real.sq_sqrt hp.le
  have nz := FoldedMeridianUndilation.stretch_ne_zero hp unit
  have hl : 0 < length := norm_pos_iff.mpr nz
  have linkEq : points = link scale field := funext fun first => funext fun second =>
    FoldedMeridianUndilation.physical_eq field param first second
  have data := link_data hs reg nz
  change Nonempty (Gauge raw (jetAt (link scale field) beta label) scale length) ∧ _ at data
  rw [← linkEq] at data
  obtain ⟨⟨gauge⟩, physicalUnit, perps⟩ := data
  have hu : ⟪phys.point, phys.point⟫_ℝ = 1 := (real_inner_self_eq_norm_sq _).trans (by rw [show ‖phys.point‖ = 1 from physicalUnit, one_pow])
  by_cases zero : jetArea phys = 0
  · left
    rw [trace_decomp dim points beta label hu perps]
    change _ / ‖jetArea phys‖ = 0
    rw [zero, norm_zero, div_zero]
  · have trans := trace_transport dim points beta label gauge hs hl hr (hs2.symm ▸ dimEq) hu perps zero
    have rad := radius_scale gauge hl unit physicalUnit
    have den := normal_factor gauge hs hl hr zero
    have hmass : normSq ≠ 0 := by
      change mass param (blade raw (Real.sin beta)) ≠ 0
      rw [← hs2]; exact den.1
    refine Or.inr ⟨hmass, ?_⟩
    change √(1 - phys.point 2^2) * _ = √(1 - raw.point 2^2) / √(1 - (1-param)*(direction (jetArea raw) 2)^2) * rayTrace raw param radius
    rw [← hs2, rad, den.2, trans]
    have fpos : 0 < factor scale length radius := by unfold factor; positivity
    have npos := norm_pos_iff.mpr zero
    have bpos : ‖blade raw radius‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      intro vanish
      have nzMass := den.1
      change mass (scale^2) (blade raw radius) ≠ 0 at nzMass
      simp [vanish, mass] at nzMass
    change √(1 - phys.point 2^2) * (physicalGeometry dim points beta label).trace =
      (length * √(1 - phys.point 2^2)) / (factor scale length radius * ‖jetArea phys‖ / ‖blade raw radius‖) *
      (factor scale length radius * ‖jetArea phys‖ / (length * ‖blade raw radius‖) * (physicalGeometry dim points beta label).trace)
    field_simp [fpos.ne', npos.ne', hl.ne', bpos]

end Cartan.FoldedForceNormalizedLink
