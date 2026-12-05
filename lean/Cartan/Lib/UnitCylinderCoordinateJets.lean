import Cartan.Lib.UnitCylinderChartCometric
import Cartan.Lib.AngularCylinderContactHessian

noncomputable section

open Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.UnitCylinderCoordinateJets

open AngularCylinder

abbrev axis (index : Fin 6) : Coords 6 := Pi.single index 1

def column {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (chart : Coords 6 → Target) (site : Coords 6) (index : Fin 6) :=
  fderiv ℝ chart site (axis index)

theorem column_eq {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {chart : Coords 6 → Target} {site : Coords 6} (diff : DifferentiableAt ℝ chart site) (index : Fin 6) :
    coordinateDeriv chart site index = column chart site index :=
  (diff.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update site index _) (by simp)).deriv

variable {chart : Coords 6 → Point 6} {site : Coords 6} {field : Point 6 → ℝ}

def acceleration (chart : Coords 6 → Point 6) (site : Coords 6) (first second : Fin 6) :=
  fderiv ℝ (fderiv ℝ chart) site (axis first) (axis second)

theorem acceleration_symm (smooth : ContDiffAt ℝ 2 chart site) (first second : Fin 6) :
    acceleration chart site first second = acceleration chart site second first :=
  smooth.isSymmSndFDerivAt (by norm_num) _ _

theorem column_rate (smooth : ContDiffAt ℝ 2 chart site) (first second : Fin 6) :
    HasDerivAt (fun arg => column chart (Function.update site first arg) second)
      (acceleration chart site first second) (site first) := by
  have diff := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have rate := diff.hasFDerivAt.comp_hasDerivAt_of_eq (site first) (hasDerivAt_update site first (site first)) (by simp)
  exact ((ContinuousLinearMap.apply ℝ (Point 6) (axis second)).hasFDerivAt.comp_hasDerivAt _ rate)

theorem pairing_rate {left right : ℝ → Point 6} {leftRate rightRate : Point 6} {time : ℝ}
    (first : HasDerivAt left leftRate time) (second : HasDerivAt right rightRate time) :
    HasDerivAt (fun arg => pairing (left arg) (right arg))
      (pairing leftRate (right time) + pairing (left time) rightRate) time := by
  have firstTime := (ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt time first
  have nextTime := (ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt time second
  have firstSpace := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt time first
  have nextSpace := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt time second
  convert (firstTime.mul nextTime).add (firstSpace.inner ℝ nextSpace) using 1 <;>
    simp [pairing, Function.comp_def] <;> first | rfl | ring

theorem coordinate_tendsto (site : Coords 6) (index : Fin 6) :
    Tendsto (Function.update site index) (𝓝 (site index)) (𝓝 site) := by
  simpa using (continuous_const.update index continuous_id : Continuous (Function.update site index)).tendsto (site index)

def gramField (chart : Coords 6 → Point 6) (site : Coords 6) : SqMat 6 :=
  Matrix.of fun row col => pairing (column chart site row) (column chart site col)

theorem metric_rate {metric : Coords 6 → SqMat 6} (smooth : ContDiffAt ℝ 2 chart site)
    (metricEq : metric =ᶠ[𝓝 site] gramField chart) (index row col : Fin 6) :
    coordinateDeriv metric site index row col = pairing (acceleration chart site index row) (column chart site col) +
      pairing (column chart site row) (acceleration chart site index col) := by
  have rate : HasDerivAt (fun arg => gramField chart (Function.update site index arg))
      (Matrix.of fun row col => pairing (acceleration chart site index row) (column chart site col) +
        pairing (column chart site row) (acceleration chart site index col)) (site index) := by
    apply hasDerivAt_pi.mpr
    intro row
    apply hasDerivAt_pi.mpr
    intro col
    simpa only [gramField, Matrix.of_apply, Function.update_eq_self] using pairing_rate (column_rate smooth index row) (column_rate smooth index col)
  exact congrFun (congrFun (rate.congr_of_eventuallyEq (metricEq.comp_tendsto (coordinate_tendsto site index))).deriv row) col

theorem koszul {metric : Coords 6 → SqMat 6} (smooth : ContDiffAt ℝ 2 chart site)
    (metricEq : metric =ᶠ[𝓝 site] gramField chart) (row col lower : Fin 6) :
    coordinateDeriv metric site row lower col + coordinateDeriv metric site col lower row -
      coordinateDeriv metric site lower row col = 2 * pairing (column chart site lower) (acceleration chart site row col) := by
  simp only [metric_rate smooth metricEq, acceleration_symm smooth col row,
    acceleration_symm smooth row lower, acceleration_symm smooth col lower,
    dot_comm (acceleration chart site lower col) (column chart site row)]
  ring

theorem column_tangent (diff : DifferentiableAt ℝ chart site)
    (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1) (index : Fin 6) :
    IsCylTangent (chart site) (column chart site index) := by
  have rate := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt _
    (UnitCylinderChartCometric.line_rate diff index)
  have flat : (fun arg => ‖(chart (Function.update site index arg)).2‖ ^ 2) =ᶠ[𝓝 (site index)] fun _ => (1 : ℝ) :=
    ((coordinate_tendsto site index).eventually unit).mono fun arg h => by simp [h]
  have zero := rate.norm_sq.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq flat)
  change 2 * inner ℝ (chart (Function.update site index (site index))).2 (coordinateDeriv chart site index).2 = 0 at zero
  rw [Function.update_eq_self, column_eq diff] at zero
  unfold IsCylTangent
  linarith

theorem height_pair (diff : DifferentiableAt ℝ chart site) (fieldDiff : DifferentiableAt ℝ field (chart site))
    (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (reads : field ∘ chart =ᶠ[𝓝 site] fun coord => coord 2) (index : Fin 6) :
    pairing (grad field (chart site)) (column chart site index) = (axis 2) index := by
  rw [dot_grad fieldDiff (column_tangent diff unit index)]
  have jet := reads.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp site fieldDiff diff, (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 6) site).fderiv] at jet
  have eqn := DFunLike.congr_fun jet (axis index)
  change fderiv ℝ field (chart site) (column chart site index) = (axis index) 2 at eqn
  rw [eqn]
  by_cases same : index = 2 <;> simp [axis, same, eq_comm]

theorem hessian_column {field : Point 6 → ℝ} (smooth : ContDiffAt ℝ 2 chart site)
    (fieldSmooth : ContDiffAt ℝ ∞ field (chart site)) (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (reads : field ∘ chart =ᶠ[𝓝 site] fun coord => coord 2) (row col : Fin 6) :
    hessian field (chart site) (column chart site row) (column chart site col) =
      -pairing (grad field (chart site)) (acceleration chart site row col) := by
  have diff := smooth.differentiableAt (by norm_num)
  have nearField := diff.continuousAt.tendsto.eventually ((fieldSmooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have near : (fun coord => pairing (grad field (chart coord)) (column chart coord col)) =ᶠ[𝓝 site]
      fun _ => (axis 2) col := by
    filter_upwards [smooth.eventually (by simp), nearField, eventually_eventually_nhds.mpr unit, eventually_eventually_nhds.mpr reads] with coord hs hf hu hr
    exact height_pair (hs.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)) hu hr col
  have gradRate := (gradSmoothAt fieldSmooth).differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt_of_eq
    (site row) (UnitCylinderChartCometric.line_rate diff row) (by simp)
  have flat := (pairing_rate gradRate (column_rate smooth row col)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq (near.comp_tendsto (coordinate_tendsto site row)))
  simp only [Function.comp_apply, Function.update_eq_self, column_eq diff] at flat
  rw [hessian, tangent_fixed (column_tangent diff unit row), tangent_fixed (column_tangent diff unit col)]
  exact eq_neg_of_add_eq_zero_left flat

end Cartan.UnitCylinderCoordinateJets
