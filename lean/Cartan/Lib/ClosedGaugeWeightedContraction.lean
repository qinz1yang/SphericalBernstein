import Cartan.Lib.ClosedGaugeCurvatureTrace

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open Cartan.PhysicalChordGauge Cartan.PhysicalDistanceBochnerForms Cartan.ChordHeatAreaCalculus
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold Cartan.ClosedChartGreenFormula
open Cartan.ClosedGaugeProjectionJets Cartan.ClosedChartWeakBracket Cartan.ClosedGaugeCurvatureTrace

namespace Cartan.ClosedGaugeWeightedContraction

variable {amb half : ℕ} {surface : Set (Vec amb)} {distance test : Vec amb → ℝ} {point : Vec amb}

def weightedSlope (extn : Extension surface) (distance test : Vec amb → ℝ) (point : Vec amb) :=
  test point • extn.slope distance point

def component (extn : Extension surface) (distance test : Vec amb → ℝ) (vec point : Vec amb) :=
  ⟪vec, fderiv ℝ (extn.slope distance) point
    (bracketField surface (fun p => extn.proj p vec) (weightedSlope extn distance test) point)⟫_ℝ

def contraction (extn : Extension surface) (distance test : Vec amb → ℝ) (point : Vec amb) :=
  ∑ index, component extn distance test (EuclideanSpace.basisFun (Fin amb) ℝ index) point

theorem weighted_regular (extn : Extension surface) (reg : ContDiff ℝ 2 distance) (testReg : ContDiff ℝ 1 test) :
    ContDiff ℝ 1 (weightedSlope extn distance test) := testReg.fun_smul (extn.slope_regular reg)

theorem weighted_mem (extn : Extension surface) (distance test : Vec amb → ℝ) (mem : point ∈ surface) :
    weightedSlope extn distance test point ∈ tangentSpaceT surface point :=
  Submodule.smul_mem _ _ (extn.slope_mem distance mem)

theorem contraction_integral (extn : Extension surface) (charts : ClosedCharts half surface)
    (reg : ContDiff ℝ 2 distance) (testReg : ContDiff ℝ 1 test) :
    Integrable (contraction extn distance test) (areaMeasure half surface) ∧
    (∫ point, contraction extn distance test point ∂areaMeasure half surface) = 0 := by
  have compInt (vec : Vec amb) : Integrable (component extn distance test vec) (areaMeasure half surface) := by
    apply area_integrable charts
    exact continuousOn_const.inner (((extn.slope_regular reg).continuous_fderiv (by decide)).continuousOn.clm_apply
      (bracket_continuousOn charts (extn.regular.clm_apply contDiff_const) (weighted_regular extn reg testReg)))
  have compZero (vec : Vec amb) : (∫ point, component extn distance test vec point ∂areaMeasure half surface) = 0 := by
    let form := toDual ℝ (Vec amb) vec
    have jet (p : Vec amb) := (form.hasFDerivAt.comp p ((extn.slope_regular reg).differentiable (by decide) p).hasFDerivAt).fderiv
    convert bracket_integral charts (extn.regular.clm_apply (g := fun _ => vec) contDiff_const) (weighted_regular extn reg testReg)
      (fun _ hp => extn.proj_mem vec hp) (fun _ hp => weighted_mem extn distance test hp) (form.contDiff.comp (extn.slope_regular reg)) using 1
    apply integral_congr_ae
    filter_upwards with point
    rw [jet]
    rfl
  constructor
  · exact integrable_finsetSum _ (fun _ _ => compInt _)
  · simp only [contraction, integral_finsetSum _ (fun _ _ => compInt _), compZero, Finset.sum_const_zero]

theorem div_weighted (extn : Extension surface) (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) (testReg : ContDiff ℝ 1 test) :
    tangentialDivergenceT surface (weightedSlope extn distance test) point =
      test point * testLaplacian surface distance point + fderiv ℝ test point (extn.slope distance point) := by
  unfold weightedSlope
  rw [divergence_smul point ((extn.slope_regular reg).differentiable (by decide) _) (testReg.differentiable (by decide) _),
    extn.div_slope charts mem reg, ← extn.agrees mem, extn.fixed mem (extn.slope_mem distance mem)]

theorem contraction_eq (extn : Extension surface) (charts : ClosedCharts half surface) (mem : point ∈ surface)
    (reg : ContDiff ℝ 2 distance) (testReg : ContDiff ℝ 1 test) :
    let slope := extn.slope distance point
    let jac := fderiv ℝ (extn.slope distance) point
    let lap := testLaplacian surface distance point
    contraction extn distance test point = test point * (lap ^ 2 - gaussRemainder surface distance 0 point) +
      lap * fderiv ℝ test point slope - fderiv ℝ test point (extn.proj point (jac slope)) := by
  let slope := extn.slope distance point
  let jac := fderiv ℝ (extn.slope distance) point
  let proj := extn.proj point
  let jet := fderiv ℝ extn.proj point slope
  let lap := testLaplacian surface distance point
  let mean := meanCurvatureT surface point
  let base := EuclideanSpace.basisFun (Fin amb) ℝ
  let diff := fderiv ℝ test point
  let value := test point
  let div := value * lap + diff slope
  have weightJet := ((testReg.differentiable (by decide) point).hasFDerivAt.smul
    ((extn.slope_regular reg).differentiable (by decide) point).hasFDerivAt).fderiv
  change fderiv ℝ (weightedSlope extn distance test) point = _ at weightJet
  have entry (vec : Vec amb) : component extn distance test vec point =
      div * ⟪vec, jac (proj vec)⟫_ℝ - value * (⟪mean, vec⟫_ℝ * ⟪vec, jac slope⟫_ℝ) +
      value * ⟪vec, jac (jet vec)⟫_ℝ - value * ⟪vec, jac (jac (proj vec))⟫_ℝ - ⟪vec, jac slope⟫_ℝ * diff (proj vec) := by
    unfold component bracketField
    rw [extn.div_column charts mem, div_weighted extn charts mem reg testReg, extn.column_jet, weightJet]
    simp only [weightedSlope, map_add, map_sub, map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      inner_sub_right, inner_add_right, real_inner_smul_right]
    change div * _ - _ * (value * _) + _ - _ = _
    dsimp only [div, value, diff, lap, jac, jet, proj, mean, slope]
    ring
  have sumTrace (op : Vec amb →L[ℝ] Vec amb) : (∑ i, ⟪base i, op (base i)⟫_ℝ) = opTrace op :=
    (LinearMap.trace_eq_sum_inner op.toLinearMap base).symm
  have projectedTrace : opTrace (jac ∘L proj) = lap := by
    dsimp only [opTrace, proj]; rw [extn.agrees mem, trace_projected]
    exact extn.div_slope charts mem reg
  have derivSum : (∑ i, ⟪base i, jac slope⟫_ℝ * diff (proj (base i))) = diff (proj (jac slope)) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun vec => diff (proj vec)) (base.sum_repr' (jac slope))
  have curv := curvature_trace extn charts mem reg
  change opTrace (jac ∘L jet) - opTrace ((jac ∘L jac) ∘L proj) - ⟪mean, jac slope⟫_ℝ = _ at curv
  change (∑ i, component extn distance test (base i) point) = value * (lap ^ 2 - _) + lap * diff slope - diff (proj (jac slope))
  simp_rw [entry]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, derivSum, base.sum_inner_mul_inner,
    show (∑ i, ⟪base i, jac (proj (base i))⟫_ℝ) = _ from sumTrace (jac ∘L proj), projectedTrace,
    show (∑ i, ⟪base i, jac (jet (base i))⟫_ℝ) = _ from sumTrace (jac ∘L jet),
    show (∑ i, ⟪base i, jac (jac (proj (base i)))⟫_ℝ) = _ from sumTrace ((jac ∘L jac) ∘L proj)]
  dsimp only [div]
  linear_combination value * curv

end Cartan.ClosedGaugeWeightedContraction
