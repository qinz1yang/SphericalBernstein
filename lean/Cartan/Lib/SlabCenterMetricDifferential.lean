import Cartan.Lib.SlabCenterTubeColumns

noncomputable section

open Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.SlabCenterMetricDifferential

open BindingCayleyColumns FoldedContactGram SlabCenterTubeColumns

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def clock (param time : ℝ) (index : Fin 6) := if index = 0 then (timeRate param time)⁻¹ else 0

def clockJet (param time : ℝ) (axis col : Fin 3) :=
  if axis = 0 ∧ col = 0 then deriv (fun arg => (timeRate param arg)⁻¹) time else 0

theorem clockJet_symm (param time : ℝ) (row col : Fin 3) :
    clockJet param time row col = clockJet param time col row := by simp [clockJet, and_comm]

theorem metric_entry (points : Field (Vec 3)) (param : ℝ) (pos : Coords 6) (row col : Fin 6) :
    tubeMetric points param pos row col =
      clock param (pos 0) row * clock param (pos 0) col +
        ⟪coordinateDeriv (tubeChart points) pos row, coordinateDeriv (tubeChart points) pos col⟫_ℝ := by
  by_cases hr : row = 0 <;> by_cases hc : col = 0 <;> simp [tubeMetric, clock, hr, hc, sq, add_comm]

theorem active_metric {points : Field (Vec 3)} {param time label : ℝ} (frame : Frame points param time label)
    (row col : Fin 3) : tubeMetric points param (center time label 0) (row.castAdd 3) (col.castAdd 3) =
      clock param time (row.castAdd 3) * clock param time (col.castAdd 3) +
        ⟪firstAngular points time label row, firstAngular points time label col⟫_ℝ := by
  rw [metric_entry, active_velocity frame, active_velocity frame, columns_zero, columns_zero, inner_insert]; rfl

theorem cross_metric {points : Field (Vec 3)} {param time label : ℝ} (frame : Frame points param time label)
    (row col : Fin 3) : tubeMetric points param (center time label 0) (row.castAdd 3) (col.natAdd 3) = 0 := by
  rw [metric_entry, active_velocity frame, real_inner_comm, orbit_orthogonal]
  have ne : col.natAdd 3 ≠ (0 : Fin 6) := by fin_cases col <;> decide
  simp only [clock, ite_eq_right ne, mul_zero, add_zero]

abbrev chamber := Set.Ioo (0 : ℝ) (Real.pi / 6)

def FrameOn (points : Field (Vec 3)) (param : ℝ) :=
  ∀ time label, label ∈ chamber → Frame points param time label

theorem active_line {points : Field (Vec 3)} {param time label : ℝ}
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label)) (frames : FrameOn points param)
    (inside : label ∈ chamber) (axis index : Fin 3) :
    HasDerivAt (fun arg => coordinateDeriv (tubeChart points) (chartSite (line time label axis arg)) (index.castAdd 3))
      (insertMeridian (secondAngular points time label axis index)) (stations time label axis) := by
  apply (insertMeridian.hasFDerivAt.comp_hasDerivAt _ (column_line smooth (frames _ _ inside) axis index)).congr_of_eventuallyEq
  have near : ∀ᶠ arg in 𝓝 (stations time label axis), (line time label axis arg).2.1 ∈ chamber := by
    fin_cases axis
    · exact Eventually.of_forall fun _ => inside
    · exact isOpen_Ioo.mem_nhds inside
    · exact Eventually.of_forall fun _ => inside
  filter_upwards [near] with arg ha using active_velocity (frames _ _ ha) _ index

def diagonalLinear : Vec 3 →L[ℝ] Mat := LinearMap.toContinuousLinearMap
  { toFun := diagonalOf
    map_add' := by intro first second; ext row col; fin_cases row <;> fin_cases col <;>
                      simp [diagonalOf, frameMatrix] <;> ring
    map_smul' := by intro scalar vec; ext row col; fin_cases row <;> fin_cases col <;>
                      simp [diagonalOf, frameMatrix] <;> ring }

theorem velocity_diff {points : Field (Vec 3)} {param time label : ℝ}
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label)) (frames : FrameOn points param)
    (inside : label ∈ chamber) (axis : Fin 3) (index : Fin 6) :
    DifferentiableAt ℝ (fun arg => coordinateDeriv (tubeChart points) (chartSite (line time label axis arg)) index)
      (stations time label axis) := by
  refine Fin.addCases (m := 3) (n := 3) (fun col => (active_line smooth frames inside axis col).differentiableAt) ?_ index
  intro col
  let curve := fun arg => let pos := line time label axis arg
    parallelSlice points pos.1 pos.2.1 pos.2.2
  have cd : DifferentiableAt ℝ curve (stations time label axis) := by
    fin_cases axis
    · simpa [curve, line, parallelSlice, stations] using (time_line (frames _ _ inside).positionDiff).differentiableAt
    · simpa [curve, line, parallelSlice, stations] using (label_line (frames _ _ inside).positionDiff).differentiableAt
    · exact (trig_line (points time label) (sliceNormal points time label)).differentiableAt
  have diag := diagonalLinear.differentiableAt.comp _ cd
  let gen := generator col + generator col
  have rot : DifferentiableAt ℝ (fun arg => gen * diagonalLinear (curve arg) + diagonalLinear (curve arg) * genᵀ)
      (stations time label axis) := ((differentiableAt_const (c := gen)).mul diag).add (diag.mul (differentiableAt_const (c := genᵀ)))
  simp only [chartSite, orbit_velocity]
  exact observe.differentiableAt.comp _ (rot.prodMk (differentiableAt_const (c := (0 : ℝ))))

theorem clock_diff {param : ℝ} (positive : 0 < param) (time : ℝ) :
    DifferentiableAt ℝ (fun arg => (timeRate param arg)⁻¹) time := by
  unfold timeRate; fun_prop (disch := positivity)

theorem clock_line {param : ℝ} (positive : 0 < param) (time label : ℝ) (axis : Fin 3) (index : Fin 6) :
    HasDerivAt (fun arg => clock param (line time label axis arg).1 index)
      (if axis = 0 ∧ index = 0 then deriv (fun arg => (timeRate param arg)⁻¹) time else 0) (stations time label axis) := by
  by_cases hi : index = 0
  · subst index
    fin_cases axis
    · simpa [clock, line, stations] using (clock_diff positive time).hasDerivAt
    · simpa [clock, line, stations] using hasDerivAt_const label (timeRate param time)⁻¹
    · simpa [clock, line, stations] using hasDerivAt_const (0 : ℝ) (timeRate param time)⁻¹
  · simpa [clock, hi] using hasDerivAt_const (stations time label axis) (0 : ℝ)

theorem metric_line {points : Field (Vec 3)} {param time label : ℝ} (positive : 0 < param)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label)) (frames : FrameOn points param)
    (inside : label ∈ chamber) (axis row col : Fin 3) :
    coordinateDeriv (tubeMetric points param) (center time label 0) (axis.castAdd 3) (row.castAdd 3) (col.castAdd 3) =
      clockJet param time axis row * clock param time (col.castAdd 3) +
      clock param time (row.castAdd 3) * clockJet param time axis col +
      (⟪firstAngular points time label row, secondAngular points time label axis col⟫_ℝ +
      ⟪secondAngular points time label axis row, firstAngular points time label col⟫_ℝ) := by
  let pos := fun arg => chartSite (line time label axis arg)
  let arg := stations time label axis
  let vel := fun index value => coordinateDeriv (tubeChart points) (pos value) index
  let tick := fun index value => clock param (line time label axis value).1 index
  let metric := fun value => tubeMetric points param (pos value)
  have eqn (value first second) : metric value first second = tick first value * tick second value +
      ⟪vel first value, vel second value⟫_ℝ := metric_entry points param (pos value) first second
  have vd (index) : DifferentiableAt ℝ (vel index) arg := velocity_diff smooth frames inside axis index
  have td (index) : DifferentiableAt ℝ (tick index) arg := (clock_line positive time label axis index).differentiableAt
  have entryDiff (first second : Fin 6) : DifferentiableAt ℝ (fun value => metric value first second) arg := by
    simp_rw [eqn]; exact ((td first).mul (td second)).add ((vd first).inner ℝ (vd second))
  let fromPi : (Fin 6 → Fin 6 → ℝ) →L[ℝ] SqMat 6 := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have md : DifferentiableAt ℝ metric arg := fromPi.differentiableAt.comp arg
    (differentiableAt_pi.mpr fun first => differentiableAt_pi.mpr fun second => entryDiff first second)
  let entry := (Matrix.entryLinearMap ℝ ℝ (row.castAdd 3) (col.castAdd 3)).toContinuousLinearMap
  have scalar := entry.hasFDerivAt.comp_hasDerivAt arg md.hasDerivAt
  have tickJet (index : Fin 3) : HasDerivAt (tick (index.castAdd 3)) (clockJet param time axis index) arg := by
    convert clock_line positive time label axis (index.castAdd 3) using 1
    fin_cases index <;> simp [clockJet]
  have av (index : Fin 3) : HasDerivAt (vel (index.castAdd 3)) (insertMeridian (secondAngular points time label axis index)) arg :=
    active_line smooth frames inside axis index
  have paired := ((tickJet row).mul (tickJet col)).add ((av row).inner ℝ (av col))
  have same := scalar.unique (paired.congr_of_eventuallyEq (Eventually.of_forall fun value => eqn value _ _))
  have base : pos arg = center time label 0 := congrArg chartSite (line_base time label axis)
  change (deriv metric arg) (row.castAdd 3) (col.castAdd 3) = _ at same
  simp only [vel, tick, base, show line time label axis arg = _ from line_base time label axis,
    active_velocity (frames _ _ inside), columns_zero, inner_insert] at same
  unfold coordinateDeriv
  simp_rw [update_site]
  have station : center time label 0 (axis.castAdd 3) = arg := by fin_cases axis <;> rfl
  rw [station]; exact same

theorem koszul_entry {points : Field (Vec 3)} {param time label : ℝ} (positive : 0 < param)
    (smooth : ContDiffAt ℝ 2 (Function.uncurry points) (time, label)) (frames : FrameOn points param)
    (inside : label ∈ chamber) (row col lower : Fin 3) :
    let metricDeriv := fun axis first second : Fin 3 => coordinateDeriv (tubeMetric points param) (center time label 0)
      (axis.castAdd 3) (first.castAdd 3) (second.castAdd 3)
    metricDeriv row lower col + metricDeriv col lower row - metricDeriv lower row col = 2 *
      (clock param time (lower.castAdd 3) * clockJet param time row col +
        ⟪firstAngular points time label lower, secondAngular points time label row col⟫_ℝ) := by
  dsimp only
  simp only [metric_line positive smooth frames inside]
  rw [clockJet_symm param time col row, second_symm points time label col row,
    clockJet_symm param time lower col, clockJet_symm param time lower row,
    second_symm points time label lower col, second_symm points time label lower row,
    real_inner_comm (secondAngular points time label col lower)]
  ring

end Cartan.SlabCenterMetricDifferential
