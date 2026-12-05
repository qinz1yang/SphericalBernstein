import Cartan.Lib.AngularResidualChartRate
import Cartan.Lib.AngularResidualTraceRules

noncomputable section

open Set Topology Filter
open scoped InnerProductSpace ContDiff

namespace Cartan.AngularResidualFlux

open Cartan.Round Cartan.Axial Cartan.NormalTube Cartan.AngularResidualCurvature
open Cartan.AngularResidualGramRate Cartan.AngularResidualTraceRules Cartan.AngularResidualWeight
open Cartan.AngularResidualDensityJet Cartan.AngularResidualChartRate

def fluxVector (scale : ℝ) (normal : Space 7 → Space 7) (point velocity : Space 7) :=
  let speed := ⟪velocity, normal point⟫_ℝ
  let weight := compactWeight scale (axial point) (axial (normal point))
  weight • (velocity - speed • normal point) -
    (speed * radialFactor scale (axial point) * lengthSlope scale (axial (normal point))) • heightTangent normal point

private theorem product_rule {left right : Space 5 → ℝ} {base : Space 5} (vector : Space 5)
    (leftDiff : DifferentiableAt ℝ left base) (rightDiff : DifferentiableAt ℝ right base) :
    fderiv ℝ (left * right) base vector = left base * fderiv ℝ right base vector + right base * fderiv ℝ left base vector := by
  rw [(leftDiff.hasFDerivAt.mul rightDiff.hasFDerivAt).fderiv]; rfl

theorem flux_trace {carrier : Set (Space 7)} {normal : Space 7 → Space 7} {chart field : Space 5 → Space 7}
    {domain : Set (Space 5)} {base : Space 5} {scale : ℝ} (scale_mem : scale ∈ Icc 0 1)
    (data : IsNormalChart carrier normal chart domain) (member : base ∈ domain) (height_pos : 0 < axial (chart base))
    (fieldDiff : DifferentiableAt ℝ field base) (horizontal : axial (field base) = 0) (radial : ⟪field base, chart base⟫_ℝ = 0) :
    fixedHeightRate scale chart field base (normal (chart base)) =
    chartTrace chart (fun coord => fluxVector scale normal (chart coord) (field coord)) base -
      ⟪field base, normal (chart base)⟫_ℝ * compactWeight scale (axial (chart base)) (axial (normal (chart base))) /
        normalLength scale (axial (normal (chart base))) ^ 2 * forceAt scale ⟨chart, base⟩ (normal (chart base)) := by
  let unit := normal ∘ chart
  let height := axial ∘ chart
  let component := axial ∘ unit
  let speed := fun coord => ⟪field coord, unit coord⟫_ℝ
  let tangent := field - speed • unit
  let vertical := heightTangent normal ∘ chart
  let weight := radialFactor scale ∘ height
  let length := normalLength scale ∘ component
  let slope := lengthSlope scale ∘ component
  let total := weight * length
  let coeff := speed * weight * slope
  let along := AngularResidualTraceRules.coordinates chart base (tangent base)
  let up := AngularResidualTraceRules.coordinates chart base pole
  let axisMap : Space 7 →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 6)
  have centerDiff := data.diffX member
  have unitDiff : DifferentiableAt ℝ unit base := data.diffN member
  have heightJet : HasFDerivAt height (axisMap.comp (fderiv ℝ chart base)) base := axisMap.hasFDerivAt.comp base centerDiff.hasFDerivAt
  have componentDiff : DifferentiableAt ℝ component base := axisMap.differentiableAt.comp base unitDiff
  have speedDiff : DifferentiableAt ℝ speed base := fieldDiff.inner ℝ unitDiff
  have tangentDiff : DifferentiableAt ℝ tangent base := fieldDiff.sub (speedDiff.smul unitDiff)
  have verticalEq : vertical = (fun _ => pole) - height • chart - component • unit := funext fun _ => heightTangent_eq ..
  have verticalDiff : DifferentiableAt ℝ vertical base := verticalEq ▸
    ((differentiableAt_const pole).sub (heightJet.differentiableAt.smul centerDiff)).sub (componentDiff.smul unitDiff)
  have valid := weightInterior scale_mem data member height_pos
  have wtJet := ((hasDerivAt_radialFactor scale_mem height_pos).differentiableAt.hasDerivAt).comp_hasFDerivAt base heightJet.differentiableAt.hasFDerivAt
  have lenJet := (hasDerivAt_length valid).comp_hasFDerivAt base componentDiff.hasFDerivAt
  have slopeJet := ((hasDerivAt_lengthSlope valid).differentiableAt.hasDerivAt).comp_hasFDerivAt base componentDiff.hasFDerivAt
  have wtDiff : DifferentiableAt ℝ weight base := wtJet.differentiableAt
  have lenDiff : DifferentiableAt ℝ length base := lenJet.differentiableAt
  have slopeDiff : DifferentiableAt ℝ slope base := slopeJet.differentiableAt
  have totalDiff : DifferentiableAt ℝ total base := wtDiff.mul lenDiff
  have coeffDiff : DifferentiableAt ℝ coeff base := (speedDiff.mul wtDiff).mul slopeDiff
  have centerAlong : fderiv ℝ chart base along = tangent base := by
    rw [synthesis]
    apply (data.eq_tangentPart member _ _ _).symm
    · change ⟪field base - speed base • unit base, chart base⟫_ℝ = _
      simp only [inner_sub_left, real_inner_smul_left, radial, unit, Function.comp_apply,
        (real_inner_comm _ _).trans (data.inner_X_N member), mul_zero, sub_zero]
    · change ⟪field base - speed base • unit base, unit base⟫_ℝ = _
      simp only [inner_sub_left, real_inner_smul_left, unit, speed, Function.comp_apply, data.inner_N_N member, mul_one, sub_self]
  have heightAlong : fderiv ℝ height base along = -(speed base * component base) := by
    rw [heightJet.fderiv, ContinuousLinearMap.comp_apply, centerAlong]
    change (field base - speed base • unit base) (Fin.last 6) = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← show axial (field base) = field base (Fin.last 6) from rfl, horizontal, zero_sub]
    rfl
  have componentAlong : fderiv ℝ component base along = ⟪field base, fderiv ℝ unit base up⟫_ℝ := by
    rw [component_deriv_tangent data member, centerAlong, heightDerivative_eq]
    change ⟪field base - speed base • unit base, fderiv ℝ unit base up⟫_ℝ = _
    have orth : ⟪unit base, fderiv ℝ unit base up⟫_ℝ = 0 := (real_inner_comm _ _).trans (data.inner_dN_N member up)
    simp only [inner_sub_left, real_inner_smul_left, orth, mul_zero, sub_zero]
  have heightUp : fderiv ℝ height base up = 1 - height base ^ 2 - component base ^ 2 :=
    (heightDerivative_eq chart height base).symm.trans (heightDerivative_axial data member)
  have componentUp : fderiv ℝ component base up = -bending ⟨chart, base⟩ (unit base) :=
    (heightDerivative_eq chart component base).symm.trans (heightDerivative_component data member)
  have speedUp : fderiv ℝ speed base up = ⟪field base, fderiv ℝ unit base up⟫_ℝ + ⟪fderiv ℝ field base up, unit base⟫_ℝ :=
    fderiv_inner_apply ℝ fieldDiff unitDiff up
  have wtRate (vec) : fderiv ℝ weight base vec = deriv (radialFactor scale) (height base) * fderiv ℝ height base vec :=
    DFunLike.congr_fun wtJet.fderiv vec
  have lenRate (vec) : fderiv ℝ length base vec = slope base * fderiv ℝ component base vec :=
    DFunLike.congr_fun lenJet.fderiv vec
  have slopeRate (vec) : fderiv ℝ slope base vec = deriv (lengthSlope scale) (component base) * fderiv ℝ component base vec :=
    DFunLike.congr_fun slopeJet.fderiv vec
  have tangentTrace : chartTrace chart tangent base = chartTrace chart field base + speed base * mean chart base (unit base) := by
    rw [chartTrace_sub _ fieldDiff (speedDiff.smul unitDiff), chartTrace_smul _ speedDiff unitDiff,
      show AngularResidualTraceRules.coordinates chart base (unit base) = 0 from coordinates_normal data member,
      map_zero, add_zero, show chartTrace chart unit base = -mean chart base (unit base) from chartTrace_normal data member]; ring
  have totalAlong : fderiv ℝ total base along = _ := product_rule along wtDiff lenDiff
  have coeffUp : fderiv ℝ coeff base up = _ := product_rule up (speedDiff.mul wtDiff) slopeDiff
  rw [product_rule up speedDiff wtDiff, wtRate, slopeRate, heightUp, componentUp, speedUp] at coeffUp
  rw [wtRate, lenRate, heightAlong, componentAlong] at totalAlong
  have fluxEq : (fun coord => fluxVector scale normal (chart coord) (field coord)) = total • tangent - coeff • vertical := by
    funext coord; dsimp [fluxVector, total, tangent, coeff, vertical, weight, length, slope, component, height, speed, unit]
    rw [compactWeight_factor]
  have verticalTrace : chartTrace chart vertical base = -5 * height base + component base * mean chart base (unit base) :=
    heightTangent_trace data member
  rw [fluxEq, chartTrace_sub _ (totalDiff.smul tangentDiff) (coeffDiff.smul verticalDiff),
    chartTrace_smul _ totalDiff tangentDiff, chartTrace_smul _ coeffDiff verticalDiff, tangentTrace, verticalTrace,
    show AngularResidualTraceRules.coordinates chart base (vertical base) = up from coordinates_heightTangent data member,
    totalAlong, coeffUp]
  have scalar := integratedCoefficient scale_mem height_pos valid (mean chart base (unit base)) (bending ⟨chart, base⟩ (unit base))
  change _ = -(compactWeight scale (height base) (component base) / length base ^ 2) * forceAt scale ⟨chart, base⟩ (unit base) at scalar
  rw [compactWeight_factor] at scalar
  simp only [fixedHeightRate, compactWeight_factor, heightDerivative_eq]
  change weight base * length base * chartTrace chart field base - weight base * slope base *
    (height base * speed base + ⟪fderiv ℝ field base up, unit base⟫_ℝ) = _
  change _ = weight base * length base * _ + _ - (speed base * weight base * slope base * _ + _) -
    speed base * (weight base * length base) / length base ^ 2 * forceAt scale ⟨chart, base⟩ (unit base)
  dsimp only [weight, length, slope, component, height, unit, Pi.mul_apply, Function.comp_apply] at scalar ⊢
  linear_combination (norm := ring_nf) speed base * scalar

end Cartan.AngularResidualFlux
