import Cartan.Spec.height_third_contraction_metric_family_continuity
import Cartan.Lib.AngularAreaRegularity
import Cartan.Lib.NormalMatrixInverse

noncomputable section

open Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open FoldedSharpDistanceCharts

private theorem spatialDerivative_regular {Base Target : Type*}
    [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Base → Coords 6 → Target} {site : Base × Coords 6} {order : ℕ}
    (regular : ContDiffAt ℝ (order + 1 : ℕ) (Function.uncurry field) site) (axis : Fin 6) :
    ContDiffAt ℝ order (fun arg : Base × Coords 6 => coordinateDeriv (field arg.1) arg.2 axis) site := by
  let direction : Base × Coords 6 := (0, Pi.single axis 1)
  apply ((regular.fderiv_right (m := order) (by norm_cast)).clm_apply
    (contDiffAt_const (c := direction))).congr_of_eventuallyEq
  have oneReg := regular.of_le (show (1 : ℕ∞ω) ≤ (↑(order + 1 : ℕ) : ℕ∞ω) by norm_cast; omega)
  filter_upwards [oneReg.eventually (by decide)] with arg nearby
  let line := fun value : ℝ => (arg.1, Function.update arg.2 axis value)
  have lineDeriv : HasDerivAt line direction (arg.2 axis) :=
    (hasDerivAt_const _ arg.1).prodMk (hasDerivAt_update arg.2 axis _)
  have fieldDeriv : HasFDerivAt (Function.uncurry field) (fderiv ℝ (Function.uncurry field) arg)
      (line (arg.2 axis)) := by
    simpa only [line, Function.update_eq_self] using (nearby.differentiableAt (by decide)).hasFDerivAt
  exact (fieldDeriv.comp_hasDerivAt (arg.2 axis) lineDeriv).deriv

private theorem matrix_regular_iff_entries {Source : Type*}
    [NormedAddCommGroup Source] [NormedSpace ℝ Source] {field : Source → SqMat 6}
    {site : Source} {order : ℕ∞ω} : ContDiffAt ℝ order field site ↔
      ∀ row col, ContDiffAt ℝ order (fun arg => field arg row col) site := by
  constructor
  · intro regular row col
    exact (NormalTube.entryCLM row col).contDiff.contDiffAt.comp site regular
  · intro entries
    let pack : (Fin 6 → Fin 6 → ℝ) ≃L[ℝ] SqMat 6 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have regular : ContDiffAt ℝ order (fun arg row col => field arg row col) site :=
      contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr (entries row)
    exact pack.contDiff.contDiffAt.comp site regular

theorem height_third_contraction_metric_family_continuity :
    Cartan.Spec.height_third_contraction_metric_family_continuity := by
  intro Base _ _ family base point regular positive
  let site : Base × Coords 6 := (base, point)
  have metricReg : ContDiffAt ℝ 2 (Function.uncurry family) site := regular
  have inverseReg (row col : Fin 6) :
      ContDiffAt ℝ 1 (fun arg : Base × Coords 6 => (family arg.1 arg.2)⁻¹ row col) site :=
    Angular.contDiffAt_coordinateInv (field := Function.uncurry family)
      (matrix_regular_iff_entries.mp (metricReg.of_le (by decide))) positive.det_pos.ne' row col
  have metricDeriv (axis : Fin 6) :=
    matrix_regular_iff_entries.mp (spatialDerivative_regular (order := 1) metricReg axis)
  have connection (upper first second : Fin 6) : ContDiffAt ℝ 1
      (fun arg : Base × Coords 6 => christoffel (family arg.1) arg.2 upper first second) site := by
    unfold christoffel
    apply ContDiffAt.div_const
    exact ContDiffAt.sum fun lower _ => (inverseReg upper lower).mul
      (((metricDeriv first lower second).add (metricDeriv second lower first)).sub
        (metricDeriv lower first second))
  have hessianReg : ContDiffAt ℝ 1 (Function.uncurry (fun param => heightHessian (family param))) site :=
    matrix_regular_iff_entries.mpr fun row col => (connection 2 row col).neg
  have hessianEntry := matrix_regular_iff_entries.mp (hessianReg.of_le (show 0 ≤ (1 : ℕ∞ω) by decide))
  have thirdReg (axis first second : Fin 6) : ContDiffAt ℝ 0
      (fun arg : Base × Coords 6 => heightThird (family arg.1) arg.2 axis first second) site := by
    unfold heightThird
    apply ContDiffAt.sub
    · exact matrix_regular_iff_entries.mp (spatialDerivative_regular (order := 0) hessianReg axis) first second
    · apply ContDiffAt.sum
      intro index _
      exact (((connection index axis first).of_le (by decide)).mul (hessianEntry index second)).add
        (((connection index axis second).of_le (by decide)).mul (hessianEntry first index))
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  unfold heightThirdSq
  refine ContDiffAt.sum fun axis _ => ContDiffAt.sum fun first _ => ContDiffAt.sum fun second _ => ?_
  refine ContDiffAt.sum fun axis' _ => ContDiffAt.sum fun first' _ => ContDiffAt.sum fun second' _ => ?_
  have inverseEntry (row col : Fin 6) := (inverseReg row col).of_le (show 0 ≤ (1 : ℕ∞ω) by decide)
  exact ((((inverseEntry axis axis').mul (inverseEntry first first')).mul (inverseEntry second second')).mul
    (thirdReg axis first second)).mul (thirdReg axis' first' second')

end Cartan.Proof
