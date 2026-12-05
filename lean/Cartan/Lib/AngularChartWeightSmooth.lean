import Cartan.Lib.AngularChartIncrement
import Cartan.Lib.AngularFrameDifferential
import Cartan.Lib.NormalGraphJets

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.AngularChartWeightSmooth

open Cartan.Round Cartan.Axial Cartan.Angular Cartan.NormalTube Cartan.AngularChartIncrement

variable {Source : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]

theorem move_zero_angle (normal : Space 7 → Space 7) (point : Space 7) :
    angularDisplace normal point 0 = point := by
  simp only [angularDisplace, Real.cos_zero, Real.sin_zero, one_smul, zero_mul, zero_div, zero_smul, add_zero]
  apply PiLp.ext; intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · simp only [appendReal, WithLp.ofLp_toLp, Fin.snoc_last, axial]
  · simp [appendReal, horizontal]

theorem horizontal_ne_zero_of_interior {point : Space 7} (unit : ‖point‖ = 1)
    (inside : axial point ∈ Ioo 0 1) : horizontal point ≠ 0 := by
  have split : ‖point‖ ^ 2 = ‖horizontal point‖ ^ 2 + axial point ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, axial]
    rw [Fin.sum_univ_castSucc]; rfl
  intro hz
  rw [hz, norm_zero, unit] at split
  nlinarith [mul_pos (sub_pos.mpr inside.2) (show 0 < 1 + axial point by linarith [inside.1])]

theorem smooth_horizontal {field : Source → Space 7} {point : Source}
    (smooth : ContDiffAt ℝ ∞ field point) : ContDiffAt ℝ ∞ (fun q => horizontal (field q)) point :=
  contDiffAt_euclidean.mpr fun index => contDiffAt_euclidean.mp smooth index.castSucc

theorem smooth_axial {field : Source → Space 7} {point : Source}
    (smooth : ContDiffAt ℝ ∞ field point) : ContDiffAt ℝ ∞ (fun q => axial (field q)) point :=
  contDiffAt_euclidean.mp smooth (Fin.last 6)

theorem smooth_append {field : Source → Space 6} {height : Source → ℝ} {point : Source}
    (smooth : ContDiffAt ℝ ∞ field point) (hs : ContDiffAt ℝ ∞ height point) :
    ContDiffAt ℝ ∞ (fun q => appendReal (field q) (height q)) point := by
  apply contDiffAt_euclidean.mpr; intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · simpa only [appendReal, WithLp.ofLp_toLp, Fin.snoc_last] using hs
  · simpa [appendReal] using (contDiffAt_euclidean.mp smooth entry)

theorem smooth_move {surface : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7}
    {domain : Set (Space 5)} {speed : Space 7 → ℝ} (model : IsNormalChart surface normal chart domain)
    (test : SmoothAlong 5 surface speed) {base : Space 5} (inside : base ∈ domain)
    (height : axial (chart base) ∈ Ioo 0 1) (active : 0 < ‖sliceProjection normal (chart base)‖)
    (time : ℝ) : ContDiffAt ℝ ∞ (fun q : Parameter 5 => move normal speed q.1 (chart q.2)) (time, base) := by
  let point : Parameter 5 := (time, base)
  have hx := (model.contDiffAt_X inside).comp point contDiffAt_snd
  have hn := (model.contDiffAt_N inside).comp point contDiffAt_snd
  have hh := (smooth_horizontal hx).norm ℝ (horizontal_ne_zero_of_interior (model.norm_X inside) height)
  have angle := (hh.inv (norm_ne_zero_iff.mpr (horizontal_ne_zero_of_interior (model.norm_X inside) height))).smul (smooth_horizontal hx)
  have proj : ContDiffAt ℝ ∞ (fun q : Parameter 5 => sliceProjection normal (chart q.2)) point :=
    (smooth_horizontal hn).sub (((smooth_horizontal hn).inner ℝ angle).smul angle)
  have angleTime := (contDiffAt_fst (p := point)).mul ((model.contDiffAt_comp test inside).comp point contDiffAt_snd)
  exact smooth_append ((angleTime.cos.smul (smooth_horizontal hx)).add
    (((angleTime.sin.mul hh).div (proj.norm ℝ (norm_pos_iff.mp active)) active.ne').smul proj)) (smooth_axial hx)

def perpendicular (chart : Space 5 → Space 7) (base : Space 5) :=
  axis (Fin.last 6) - axial (chart base) • chart base - tangentPart chart base (axis (Fin.last 6))

theorem perpendicular_norm_sq {surface : Set (Space 7)} {normal : Space 7 → Space 7}
    {chart : Space 5 → Space 7} {domain : Set (Space 5)} (model : IsNormalChart surface normal chart domain)
    {base : Space 5} (inside : base ∈ domain) :
    ‖perpendicular chart base‖ ^ 2 = 1 - axial (chart base) ^ 2 - ‖tangentPart chart base (axis (Fin.last 6))‖ ^ 2 := by
  let vert : Space 7 := axis (Fin.last 6)
  let tang := tangentPart chart base vert
  have hx : ⟪vert, chart base⟫_ℝ = axial (chart base) := by simp [vert, axis, axial, EuclideanSpace.inner_single_left]
  have hv : ⟪vert, vert⟫_ℝ = 1 := by simp [vert, axis]
  have tx : ⟪tang, chart base⟫_ℝ = 0 := by
    change ⟪∑ index, _ • first chart base index, chart base⟫_ℝ = 0
    simp [sum_inner, real_inner_smul_left, first, model.inner_dX_X inside]
  have te : ⟪tang, vert⟫_ℝ = ‖tang‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ index, tangentCoeffs chart base vert index • first chart base index, vert⟫_ℝ = ⟪∑ index, _, tang⟫_ℝ
    simp only [sum_inner, real_inner_smul_left]
    apply Finset.sum_congr rfl; intro index _
    exact congrArg (tangentCoeffs chart base vert index * ·)
      ((inner_tangentPart_first chart base (isUnit_iff_ne_zero.mpr
        (metric_det_pos (model.injective_fderiv inside)).ne') vert index).symm.trans (real_inner_comm _ _))
  change ‖vert - axial (chart base) • chart base - tang‖ ^ 2 = 1 - _ ^ 2 - ‖tang‖ ^ 2
  rw [← real_inner_self_eq_norm_sq]
  have xh : ⟪chart base, vert⟫_ℝ = axial (chart base) := (real_inner_comm _ _).trans hx
  have xt : ⟪chart base, tang⟫_ℝ = 0 := (real_inner_comm _ _).trans tx
  have et : ⟪vert, tang⟫_ℝ = ‖tang‖ ^ 2 := (real_inner_comm _ _).trans te
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [hv, hx, xh, tx, xt, te, et, model.inner_X_X inside, real_inner_self_eq_norm_sq]
  ring

theorem base_radicand_pos {surface : Set (Space 7)} {normal : Space 7 → Space 7}
    {chart : Space 5 → Space 7} {domain : Set (Space 5)} (model : IsNormalChart surface normal chart domain)
    {base : Space 5} (inside : base ∈ domain) {scale : ℝ} (nonneg : 0 ≤ scale)
    (height : 0 < axial (chart base)) : 0 < 1 - (1 - scale) * ‖perpendicular chart base‖ ^ 2 := by
  have bound := perpendicular_norm_sq model inside
  nlinarith [sq_pos_of_pos height, sq_nonneg ‖tangentPart chart base (axis (Fin.last 6))‖,
    mul_nonneg nonneg (sq_nonneg ‖perpendicular chart base‖)]

theorem smooth_first_slice {field : Family 5} {point : Parameter 5} (smooth : ContDiffAt ℝ ∞ field point)
    (index : Fin 5) : ContDiffAt ℝ ∞ (fun q : Parameter 5 => first (slice field q.1) q.2 index) point := by
  apply (contDiffAt_dAlong smooth (spaceAxis index)).congr_of_eventuallyEq
  filter_upwards [(smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)] with q hq
  exact first_eq_dAlong (hq.differentiableAt (by decide)) index

theorem smooth_area_slice {field : Family 5} {point : Parameter 5} (smooth : ContDiffAt ℝ ∞ field point)
    (positive : 0 < (metric (slice field point.1) point.2).det) :
    ContDiffAt ℝ ∞ (fun q : Parameter 5 => areaElement (slice field q.1) q.2) point :=
  (contDiffAt_coordinateDet (fun row col => (smooth_first_slice smooth row).inner ℝ (smooth_first_slice smooth col))).sqrt positive.ne'

theorem smooth_weighted_slice {field : Family 5} {point : Parameter 5} {scale : ℝ}
    (smooth : ContDiffAt ℝ ∞ field point) (positive : 0 < (metric (slice field point.1) point.2).det)
    (nonneg : 0 ≤ scale) (height : axial (field point) ∈ Ioo 0 1)
    (radicand : 0 < 1 - (1 - scale) * ‖perpendicular (slice field point.1) point.2‖ ^ 2) :
    ContDiffAt ℝ ∞ (fun q : Parameter 5 => weightedElement scale (slice field q.1) q.2) point := by
  let vert : Space 7 := axis (Fin.last 6)
  let gram := fun q : Parameter 5 => metric (slice field q.1) q.2
  have hg (row col) : ContDiffAt ℝ ∞ (fun q => gram q row col) point :=
    (smooth_first_slice smooth row).inner ℝ (smooth_first_slice smooth col)
  have ht : ContDiffAt ℝ ∞ (fun q : Parameter 5 => tangentPart (slice field q.1) q.2 vert) point := by
    apply ContDiffAt.sum; intro row _
    exact (ContDiffAt.sum (s := Finset.univ) fun col _ => (contDiffAt_coordinateInv hg positive.ne' row col).mul
      ((smooth_first_slice smooth col).inner ℝ contDiffAt_const)).smul (smooth_first_slice smooth row)
  have hy := smooth_axial smooth
  have hp : ContDiffAt ℝ ∞ (fun q : Parameter 5 => perpendicular (slice field q.1) q.2) point :=
    (contDiffAt_const.sub (hy.smul smooth)).sub ht
  have hlen := (contDiffAt_const.sub (contDiffAt_const.mul (hp.norm_sq (𝕜 := ℝ)))).sqrt radicand.ne'
  have hi := hy.inv height.1.ne'
  have hr := (hi.pow 2).sub (contDiffAt_const (c := (1 : ℝ)))
  apply ContDiffAt.mul _ (smooth_area_slice smooth positive)
  apply ContDiffAt.mul (hlen.mul (hi.pow 6))
  by_cases hz : scale = 0
  · simp only [hz, ite_true]
    exact ((contDiffAt_const.mul hr).div_const 2).exp
  · simp only [if_neg hz]
    apply (contDiffAt_const.add (contDiffAt_const.mul hr)).rpow_const_of_ne
    have ge : 1 ≤ (axial (field point))⁻¹ := (one_le_inv₀ height.1).mpr height.2.le
    have radial : 0 ≤ (axial (field point))⁻¹ ^ 2 - 1 := by nlinarith
    exact (show 0 < 1 + scale * ((axial (field point))⁻¹ ^ 2 - 1) by linarith [mul_nonneg nonneg radial]).ne'

set_option maxHeartbeats 600000 in
theorem smooth_increment {surface : Set (Space 7)} {normal : Space 7 → Space 7} {chart : Space 5 → Space 7}
    {domain : Set (Space 5)} {speed : Space 7 → ℝ} (model : IsNormalChart surface normal chart domain)
    (test : SmoothAlong 5 surface speed) {base : Space 5} (inside : base ∈ domain)
    (height : axial (chart base) ∈ Ioo 0 1) (active : 0 < ‖sliceProjection normal (chart base)‖)
    {scale : ℝ} (nonneg : 0 ≤ scale) : ContDiffAt ℝ ∞
      (fun q : Parameter 5 => increment scale (move normal speed q.1) chart q.2) (0, base) := by
  let field : Family 5 := fun q => move normal speed q.1 (chart q.2)
  let stationary : Family 5 := fun q => chart q.2
  have zero : slice field 0 = chart := by funext coord; simp [field, slice, move, move_zero_angle]
  have original : ContDiffAt ℝ ∞ stationary (0, base) := (model.contDiffAt_X inside).comp _ contDiffAt_snd
  have positive := metric_det_pos (model.injective_fderiv inside)
  have radicand := base_radicand_pos model inside nonneg height.1
  have ws := smooth_weighted_slice (point := (0, base)) (scale := scale) (field := stationary) original positive nonneg height radicand
  have posMoved : 0 < (metric (slice field 0) base).det := by rwa [zero]
  have heightMoved : axial (field (0, base)) ∈ Ioo 0 1 := by
    change axial (slice field 0 base) ∈ _; rwa [zero]
  have radMoved : 0 < 1 - (1 - scale) * ‖perpendicular (slice field 0) base‖ ^ 2 := by rwa [zero]
  have wm := smooth_weighted_slice (point := (0, base)) (scale := scale) (field := field)
    (smooth_move model test inside height active 0) posMoved nonneg heightMoved radMoved
  have divisor := smooth_area_slice (field := stationary) (point := (0, base)) original positive
  change ContDiffAt ℝ ∞ (fun q : Parameter 5 => (weightedElement scale (slice field q.1) q.2 -
    weightedElement scale (slice stationary q.1) q.2) / areaElement (slice stationary q.1) q.2) (0, base)
  exact (wm.sub ws).div divisor (Real.sqrt_pos.mpr positive).ne'

end Cartan.AngularChartWeightSmooth
