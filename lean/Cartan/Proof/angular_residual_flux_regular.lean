import Cartan.Spec.angular_residual_flux_regular
import Cartan.Lib.AngularChartWeightSmooth
import Cartan.Lib.CylinderLiftCoordinates

noncomputable section

open Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AngularResidual Cartan.AngularChartWeightSmooth
open Cartan.Cylinder (inner_horizontal_axial horizontal_appendReal axial_appendReal)

private theorem flux_zero {scale : ℝ} {normal : Space 7 → Space 7} {speed : Space 7 → ℝ}
    {point : Space 7} (zeroSpeed : speed point = 0) : flux scale normal speed point = 0 := by
  have zeroAppend : appendReal (0 : Space 6) 0 = 0 := by
    apply PiLp.ext
    intro index
    refine Fin.lastCases ?_ (fun entry => ?_) index
    · exact axial_appendReal 0 0
    · simp [appendReal]
  simp [flux, velocity, normalSpeed, zeroSpeed, zeroAppend]

private theorem heightGradient_data {point normal : Space 7}
    (unitPoint : ‖point‖ = 1) (unitNormal : ‖normal‖ = 1) (orthogonal : ⟪point, normal⟫_ℝ = 0) :
    let grad := axis (Fin.last 6) - axial point • point - axial normal • normal
    ⟪grad, point⟫_ℝ = 0 ∧ ⟪grad, normal⟫_ℝ = 0 ∧
      ‖grad‖ ^ 2 = 1 - axial point ^ 2 - axial normal ^ 2 := by
  let vert : Space 7 := axis (Fin.last 6)
  let grad := vert - axial point • point - axial normal • normal
  have vp : ⟪vert, point⟫_ℝ = axial point := by simp [vert, axis, axial, EuclideanSpace.inner_single_left]
  have vn : ⟪vert, normal⟫_ℝ = axial normal := by simp [vert, axis, axial, EuclideanSpace.inner_single_left]
  have vv : ⟪vert, vert⟫_ℝ = 1 := by simp [vert, axis]
  have np : ⟪normal, point⟫_ℝ = 0 := (real_inner_comm _ _).trans orthogonal
  have gp : ⟪grad, point⟫_ℝ = 0 := by
    simp [grad, inner_sub_left, real_inner_smul_left, vp, np, unitPoint]
  have gn : ⟪grad, normal⟫_ℝ = 0 := by
    simp [grad, inner_sub_left, real_inner_smul_left, vn, orthogonal, unitNormal]
  have gv : ⟪grad, vert⟫_ℝ = 1 - axial point ^ 2 - axial normal ^ 2 := by
    simp only [grad, inner_sub_left, real_inner_smul_left, vv,
      (real_inner_comm vert point).trans vp, (real_inner_comm vert normal).trans vn]
    ring
  refine ⟨gp, gn, ?_⟩
  rw [← real_inner_self_eq_norm_sq, show ⟪grad, grad⟫_ℝ = ⟪grad, vert - axial point • point - axial normal • normal⟫_ℝ from rfl]
  simpa [inner_sub_right, real_inner_smul_right, gp, gn] using gv

private theorem velocity_data {normal : Space 7 → Space 7} {speed : Space 7 → ℝ}
    {point : Space 7} (horizontalNonzero : horizontal point ≠ 0)
    (active : 0 < ‖sliceProjection normal point‖) :
    ⟪velocity normal speed point, point⟫_ℝ = 0 ∧
      ⟪velocity normal speed point, normal point⟫_ℝ = normalSpeed normal speed point := by
  let horiz := horizontal point
  let angle := angleAt point
  let projected := sliceProjection normal point
  have normHoriz : ‖horiz‖ ≠ 0 := norm_ne_zero_iff.mpr horizontalNonzero
  have angleUnit : ⟪angle, angle⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖‖horiz‖⁻¹ • horiz‖ ^ 2 = 1
    simp [norm_smul, normHoriz]
  have projectedAngle : ⟪projected, angle⟫_ℝ = 0 := by
    change ⟪horizontal (normal point) - ⟪horizontal (normal point), angle⟫_ℝ • angle, angle⟫_ℝ = 0
    simp only [inner_sub_left, real_inner_smul_left, angleUnit, mul_one, sub_self]
  have expandHoriz : ‖horiz‖ • angle = horiz := by
    change ‖horiz‖ • (‖horiz‖⁻¹ • horiz) = horiz
    simp [smul_smul, normHoriz]
  have projectedHoriz : ⟪projected, horiz⟫_ℝ = 0 := by
    rw [← expandHoriz, real_inner_smul_right, projectedAngle, mul_zero]
  have expandNormal : horizontal (normal point) = projected + ⟪horizontal (normal point), angle⟫_ℝ • angle := by
    change _ = (_ - _) + _
    exact (sub_add_cancel _ _).symm
  have projectedNormal : ⟪projected, horizontal (normal point)⟫_ℝ = ‖projected‖ ^ 2 := by
    conv_lhs => rw [expandNormal]
    simp [inner_add_right, real_inner_smul_right, projectedAngle]
  constructor
  · rw [inner_horizontal_axial]
    simpa [velocity, horizontal_appendReal, axial_appendReal, real_inner_smul_left] using
      show (speed point * ‖horiz‖ / ‖projected‖) * ⟪projected, horiz⟫_ℝ = 0 by rw [projectedHoriz, mul_zero]
  · rw [inner_horizontal_axial]
    simp only [velocity, horizontal_appendReal, axial_appendReal, zero_mul, add_zero, real_inner_smul_left]
    change (speed point * ‖horiz‖ / ‖projected‖) * ⟪projected, horizontal (normal point)⟫_ℝ =
      ‖horiz‖ * ‖projected‖ * speed point
    rw [projectedNormal]
    field_simp [show ‖projected‖ ≠ 0 from active.ne']

private theorem slope_formula (scale height component : ℝ)
    (radicand : 1 - (1 - scale) * component ^ 2 ≠ 0) :
    componentSlope scale height component =
      (-(1 - scale) * (2 * component) / (2 * normalLength scale component)) * height⁻¹ ^ 6 *
        (if scale = 0 then Real.exp (-3 * (height⁻¹ ^ 2 - 1) / 2)
          else (1 + scale * (height⁻¹ ^ 2 - 1)) ^ (-3 - 3 / (2 * scale))) := by
  have radDeriv : HasDerivAt (fun value : ℝ => 1 - (1 - scale) * value ^ 2)
      (-(1 - scale) * (2 * component)) component := by
    convert (hasDerivAt_const component (1 : ℝ)).sub
      (((hasDerivAt_id component).pow 2).const_mul (1 - scale)) using 1
    · rfl
    · simp
      ring
  exact (((radDeriv.sqrt radicand).mul_const _).mul_const _).deriv

private theorem smooth_flux_at {scale : ℝ} (nonneg : 0 ≤ scale)
    {chart : Space 5 → Space 7} {base : Space 5} {normal : Space 7 → Space 7} {speed : Space 7 → ℝ}
    (chartSmooth : ContDiffAt ℝ ∞ chart base)
    (normalSmooth : ContDiffAt ℝ ∞ (normal ∘ chart) base)
    (speedSmooth : ContDiffAt ℝ ∞ (speed ∘ chart) base)
    (height : axial (chart base) ∈ Ioo 0 1)
    (horizontalNonzero : horizontal (chart base) ≠ 0)
    (active : 0 < ‖sliceProjection normal (chart base)‖)
    (radicand : 0 < 1 - (1 - scale) * axial (normal (chart base)) ^ 2) :
    ContDiffAt ℝ ∞ (flux scale normal speed ∘ chart) base := by
  let hpos := smooth_horizontal chartSmooth
  let hnormal := smooth_horizontal normalSmooth
  have horizNorm := hpos.norm ℝ horizontalNonzero
  have angle := (horizNorm.inv (norm_ne_zero_iff.mpr horizontalNonzero)).smul hpos
  have proj : ContDiffAt ℝ ∞ (fun coord => sliceProjection normal (chart coord)) base :=
    hnormal.sub ((hnormal.inner ℝ angle).smul angle)
  have projNorm := proj.norm ℝ (norm_pos_iff.mp active)
  have amp : ContDiffAt ℝ ∞ (fun coord => normalSpeed normal speed (chart coord)) base :=
    (horizNorm.mul projNorm).mul speedSmooth
  have vel : ContDiffAt ℝ ∞ (fun coord => velocity normal speed (chart coord)) base :=
    smooth_append (((speedSmooth.mul horizNorm).div projNorm active.ne').smul proj) contDiffAt_const
  have hy := smooth_axial chartSmooth
  have hb := smooth_axial normalSmooth
  have hr : ContDiffAt ℝ ∞ (fun coord => 1 - (1 - scale) * axial (normal (chart coord)) ^ 2) base :=
    contDiffAt_const.sub (contDiffAt_const.mul (hb.pow 2))
  have hlen := hr.sqrt radicand.ne'
  have hlenPos : 0 < normalLength scale (axial (normal (chart base))) := Real.sqrt_pos.2 radicand
  have hi := hy.inv height.1.ne'
  have radial := (hi.pow 2).sub (contDiffAt_const (c := (1 : ℝ)))
  have tail : ContDiffAt ℝ ∞ (fun coord =>
      if scale = 0 then Real.exp (-3 * ((axial (chart coord))⁻¹ ^ 2 - 1) / 2)
      else (1 + scale * ((axial (chart coord))⁻¹ ^ 2 - 1)) ^ (-3 - 3 / (2 * scale))) base := by
    by_cases zeroScale : scale = 0
    · simp only [zeroScale, ite_true]
      exact ((contDiffAt_const.mul radial).div_const 2).exp
    · simp only [ite_eq_right zeroScale]
      have bound : 1 ≤ (axial (chart base))⁻¹ := (one_le_inv₀ height.1).mpr height.2.le
      have radialNonneg : 0 ≤ (axial (chart base))⁻¹ ^ 2 - 1 := by nlinarith
      exact (contDiffAt_const.add (contDiffAt_const.mul radial)).rpow_const_of_ne
        (show 0 < 1 + scale * ((axial (chart base))⁻¹ ^ 2 - 1) by
          linarith [mul_nonneg nonneg radialNonneg]).ne'
  have weight : ContDiffAt ℝ ∞ (fun coord => compactWeight scale (axial (chart coord))
      (axial (normal (chart coord)))) base := (hlen.mul (hi.pow 6)).mul tail
  have slope : ContDiffAt ℝ ∞ (fun coord => componentSlope scale (axial (chart coord))
      (axial (normal (chart coord)))) base := by
    have numerator : ContDiffAt ℝ ∞ (fun coord => -(1 - scale) * (2 * axial (normal (chart coord)))) base :=
      contDiffAt_const.mul (contDiffAt_const.mul hb)
    have den : ContDiffAt ℝ ∞ (fun coord => 2 * normalLength scale (axial (normal (chart coord)))) base :=
      contDiffAt_const.mul hlen
    apply (((numerator.div den (mul_pos (by norm_num) hlenPos).ne').mul (hi.pow 6)).mul tail).congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually_ne radicand.ne'] with coord localRad
    exact slope_formula scale (axial (chart coord)) _ localRad
  exact (weight.smul (vel.sub (amp.smul normalSmooth))).sub
    ((amp.mul slope).smul ((contDiffAt_const.sub (hy.smul chartSmooth)).sub (hb.smul normalSmooth)))

theorem angular_residual_flux_regular : Cartan.Spec.angular_residual_flux_regular := by
  intro scale scaleRange surface normal reflected speed test
  let support := closure (Function.support speed ∩ inSpace surface)
  have zeroOff {point : Space 7} (onSurface : point ∈ inSpace surface) (off : point ∉ support) : speed point = 0 := by
    by_contra different
    exact off (subset_closure ⟨different, onSurface⟩)
  have data {point : Space 7} (onSurface : point ∈ inSpace surface) (inSupport : point ∈ support) :
      ‖point‖ = 1 ∧ axial point ∈ Ioo 0 1 ∧ 0 < ‖sliceProjection normal point‖ := by
    obtain ⟨spherePoint, mem, rfl⟩ := onSurface
    obtain ⟨interiorMem, active⟩ := test.2 spherePoint mem inSupport
    exact ⟨mem_sphere_zero_iff_norm.mp spherePoint.property, interiorMem.2, active⟩
  refine ⟨?_, ?_, ?_⟩
  · intro point patch patchAtPoint
    obtain ⟨domain, baseIn, domainOpen, chartOn, _, _, neighborhood, _, chartImage⟩ := patchAtPoint.2
    have baseEq := patchAtPoint.1
    have chartMem : ∀ coord ∈ domain, patch.chart coord ∈ inSpace surface := by
      intro coord coordIn
      exact (show patch.chart coord ∈ inSpace surface ∩ neighborhood by
        rw [← chartImage]
        exact ⟨coord, coordIn, rfl⟩).1
    have chartSmooth := chartOn.contDiffAt (domainOpen.mem_nhds baseIn)
    by_cases inSupport : point ∈ support
    · obtain ⟨unitPoint, height, active⟩ := data (baseEq ▸ chartMem _ baseIn) inSupport
      have normalData := reflected.2.1.2 point patch patchAtPoint
      have onBase := heightGradient_data (baseEq.symm ▸ unitPoint) normalData.1 normalData.2.1
      have positive : 0 < 1 - (1 - scale) * axial (normal (patch.chart patch.base)) ^ 2 := by
        rw [baseEq] at onBase ⊢
        nlinarith [onBase.2.2, sq_nonneg ‖axis (Fin.last 6) - axial point • point - axial (normal point) • normal point‖,
          sq_pos_of_pos height.1, mul_nonneg scaleRange.1 (sq_nonneg (axial (normal point)))]
      exact smooth_flux_at scaleRange.1 chartSmooth (reflected.2.1.1 point patch patchAtPoint)
        (test.1 point patch patchAtPoint) (baseEq.symm ▸ height)
        (horizontal_ne_zero_of_interior (baseEq.symm ▸ unitPoint) (baseEq.symm ▸ height))
        (baseEq.symm ▸ active) positive
    · apply (contDiffAt_const (c := (0 : Space 7))).congr_of_eventuallyEq
      have offChart : ∀ᶠ coord in 𝓝 patch.base, patch.chart coord ∈ supportᶜ :=
        chartSmooth.continuousAt (isClosed_closure.isOpen_compl.mem_nhds (baseEq.symm ▸ inSupport))
      filter_upwards [domainOpen.mem_nhds baseIn, offChart] with coord mem off
      exact flux_zero (zeroOff (chartMem coord mem) off)
  · intro point onSurface
    by_cases inSupport : point ∈ support
    · obtain ⟨unitPoint, height, active⟩ := data onSurface inSupport
      obtain ⟨patch, patchAtPoint⟩ := reflected.1 point onSurface
      have normalData := reflected.2.1.2 point patch patchAtPoint
      have orthogonal : ⟪point, normal point⟫_ℝ = 0 := patchAtPoint.1 ▸ normalData.2.1
      obtain ⟨gradPoint, gradNormal, _⟩ := heightGradient_data unitPoint normalData.1 orthogonal
      obtain ⟨velPoint, velNormal⟩ := velocity_data (speed := speed)
        (horizontal_ne_zero_of_interior unitPoint height) active
      have normalPoint : ⟪normal point, point⟫_ℝ = 0 := (real_inner_comm _ _).trans orthogonal
      constructor <;> simp only [flux, inner_sub_left, real_inner_smul_left, gradPoint, gradNormal,
        velPoint, velNormal, normalPoint, real_inner_self_eq_norm_sq, normalData.1, one_pow,
        mul_zero, mul_one, sub_self]
    · rw [flux_zero (zeroOff onSurface inSupport)]
      simp
  · intro point mem inClosure
    apply (test.2 point mem ?_).1
    apply closure_mono _ inClosure
    intro coord coordMem
    refine ⟨?_, coordMem.2⟩
    intro zeroSpeed
    exact coordMem.1 (flux_zero zeroSpeed)

end Cartan.Proof
