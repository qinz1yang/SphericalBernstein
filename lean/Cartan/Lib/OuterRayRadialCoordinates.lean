import Cartan.Lib.AxialFaceSignedTube
import Cartan.Lib.FoldedBoundedRadiusHeight
import Cartan.Lib.FoldedSignedSpeedRayChart
import Cartan.Lib.FoldedOuterMeridian

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.OuterRayRadialCoordinates

open Folded FoldedCenterPreparation SharpContinuation FoldedBindingContactGerms

abbrev Plane := ℝ × ℝ
abbrev Input := Plane × ℝ

def address (site : Plane) : Plane := (Real.log site.1, wall - site.2)

def lifted (height : Field ℝ) : Plane → ℝ := uncurry height ∘ address

theorem open_label {label : ℝ} (inside : label ∈ Ioo 0 wall) : label ∈ labels :=
  ⟨by change -(Real.pi/6) ≤ label; linarith [inside.1, Real.pi_pos],inside.2.le⟩

theorem open_sites : IsOpen {site : Plane | 0 < site.1 ∧ (address site).2 ∈ Ioo 0 wall} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_Ioo.preimage (continuous_const.sub continuous_snd))

theorem lifted_jet {height : Field ℝ} (smooth : ChamberSmooth height) {site : Plane}
    (radius : 0 < site.1) (inside : (address site).2 ∈ Ioo 0 wall) :
    DifferentiableAt ℝ (lifted height) site ∧
      fderiv ℝ (lifted height) site (1,0) = derivAxis 0 height (address site).1 (address site).2 / site.1 ∧
      fderiv ℝ (lifted height) site (0,1) = -derivAxis 1 height (address site).1 (address site).2 := by
  have diff := (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show address site ∈ univ ×ˢ Ioo 0 wall from ⟨trivial,inside⟩))).differentiableAt (by simp)
  let radial := ContinuousLinearMap.fst ℝ ℝ ℝ
  let angular := ContinuousLinearMap.snd ℝ ℝ ℝ
  have radialD := (Real.hasDerivAt_log radius.ne').hasFDerivAt.comp site radial.hasFDerivAt
  have angularD : HasFDerivAt (fun arg : Plane => wall - arg.2) (-angular) site :=
    (angular.hasFDerivAt (x := site)).neg.const_add wall
  have chain := diff.hasFDerivAt.comp site (radialD.prodMk angularD)
  change HasFDerivAt (lifted height) _ site at chain
  refine ⟨chain.differentiableAt,?_,?_⟩
  · rw [chain.fderiv, FoldedContactFrameCalculus.partial_eq diff]
    change fderiv ℝ (uncurry height) (address site) (1 * site.1⁻¹, -0) =
      fderiv ℝ (uncurry height) (address site) (1,0) / site.1
    have eqn : ((1 * site.1⁻¹, -(0:ℝ)) : Plane) = site.1⁻¹ • (1,0) := by ext <;> simp
    rw [eqn,map_smul]; simp [div_eq_mul_inv,mul_comm]
  · rw [chain.fderiv, FoldedContactFrameCalculus.partial_eq diff]
    change fderiv ℝ (uncurry height) (address site) (0 * site.1⁻¹,-1) = -fderiv ℝ (uncurry height) (address site) (0,1)
    rw [show ((0 * site.1⁻¹,-1) : Plane) = -(0,1) by ext <;> simp,map_neg]

theorem exp_bound {dim : ℕ} (positive : 0 < parameter dim) {cut time : ℝ} (cutPos : 0 < cut)
    (member : time ∈ FoldedOuterMeridian.logZone dim cut) : Real.exp time < √(parameter dim) / cut := by
  let param := parameter dim
  change cut < √(param / (param + Real.exp (2*time))) at member
  have expEq : Real.exp (2*time) = Real.exp time ^ 2 := by rw [two_mul,Real.exp_add,pow_two]
  rw [expEq] at member
  have pos : 0 < param := positive
  have den : 0 < param + Real.exp time ^ 2 := by positivity
  have sqBound := (sq_lt_sq₀ cutPos.le (Real.sqrt_nonneg _)).mpr member
  rw [Real.sq_sqrt (div_nonneg pos.le den.le)] at sqBound
  have prodBound := (lt_div_iff₀ den).mp sqBound
  apply (lt_div_iff₀ cutPos).mpr
  apply (sq_lt_sq₀ (mul_nonneg (Real.exp_pos _).le cutPos.le) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt positive.le]
  change (Real.exp time * cut)^2 < param
  nlinarith only [prodBound,mul_pos (sq_pos_of_pos cutPos) pos]

variable {data : MovingData} {rows : BandRows} {param : ℝ}

theorem chart_unit_near (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {site : Plane} (radius : 0 < site.1) (inside : (address site).2 ∈ Ioo 0 wall) (amount : ℝ) :
    ∀ᶠ arg in 𝓝 (site,amount), ‖AxialFaceSignedTube.chart data rows param arg‖ = 1 := by
  have near := (continuous_fst.continuousAt (x := (site,amount))).tendsto.eventually
    (open_sites.mem_nhds (show 0 < site.1 ∧ (address site).2 ∈ Ioo 0 wall from ⟨radius,inside⟩))
  filter_upwards [near] with arg good
  rcases arg with ⟨⟨rad,dist⟩,angle⟩
  rw [AxialFaceSignedTube.log_chart good.1, FoldedFocalMeridianCoordinates.tube_constant]
  exact FoldedTestPackedPath.meridian_unit positive tube cap buffer _ _ (open_label good.2)

theorem vertical_log {dim : ℕ} (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : Vec dim} (unit : ‖axis‖ = 1) {site : Plane} (radius : 0 < site.1)
    (valid : (address site).2 ∈ labels) (amount : ℝ) :
    FoldedSignedSpeedRayChart.vertical (FoldedSignedSpeedRayChart.chart data rows param axis) (address site,amount) =
      PhysicalGraphPlacement.meridian axis unit (fderiv ℝ (AxialFaceSignedTube.chart data rows param) (site,amount) (0,1)) := by
  let place := PhysicalGraphPlacement.meridian axis unit
  have left := FoldedSignedSpeedRayChart.vertical_rate
    ((FoldedSignedSpeedRayChart.chart_smooth positive tube cap buffer unit (address site,amount) valid).differentiableAt (by simp))
  have right := place.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amount (FoldedSignedSpeedRayChart.vertical_rate
    ((AxialFaceSignedTube.smooth positive tube cap buffer (site,amount) valid).differentiableAt (by simp)))
  apply left.unique
  apply right.congr_of_eventuallyEq (.of_forall _)
  intro angle
  exact congrArg place (AxialFaceSignedTube.log_chart (data := data) (rows := rows) (param := param) radius site.2 angle).symm

end Cartan.OuterRayRadialCoordinates
