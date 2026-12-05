import Cartan.Lib.MovingCofactorAlgebra
import Cartan.Lib.MovingRayJets

noncomputable section

open Set Complex
open scoped ContDiff Real

namespace Cartan.MovingRegularCofactorFields

open MovingSplineSpans SpatialHolomorphicJets MovingCofactorAlgebra MovingRayJets

private theorem reg_slot {field : Input → Fin 4 → ℂ} (hf : Regular chamber field) (slot : Fin 4) :
    Regular chamber (fun point => field point slot) := by
  exact ⟨fun point hp => contDiffAt_pi.mp (hf.smooth point hp) slot,
    fun pos hp => differentiable_pi.mp (hf.holomorphic pos hp) slot⟩

set_option maxHeartbeats 4000000 in
theorem fields_regular (data : MovingData) (closed : closedChart data) :
    Regular chamber (fun point => (cofactorFields data point.1 point.2.1 point.2.2).numerator) ∧
    ∀ sample : ℝ, (∀ pos ∈ chamber, positiveChart data sample pos.1 pos.2) →
      ContinuousOn (fun pos : ℝ × ℝ => (cofactorFields data sample pos.1 pos.2).multiplier) chamber := by
  let ray := rawRay data.base data.seed data.profile
  let eval (family : ℂ → Field (Fin 4 → ℂ)) (point : Input) :=
    family point.1 (chartPoint point.2).1 (chartPoint point.2).2
  let radius (pos : ℝ × ℝ) := Real.sin (chartPoint pos).1
  let axial (pos : ℝ × ℝ) := Real.cos (chartPoint pos).1
  let sine (pos : ℝ × ℝ) := Real.sin (3 * (chartPoint pos).2)
  let trig (pos : ℝ × ℝ) := Real.cos (3 * (chartPoint pos).2)
  let strip (pos : ℝ × ℝ) := radius pos ^ 3 * trig pos
  let odd (pos : ℝ × ℝ) := radius pos * sine pos
  have angles {pos : ℝ × ℝ} (hp : pos ∈ chamber) := (good_chart hp).2
  have pos_radius (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < radius pos :=
    Real.sin_pos_of_pos_of_lt_pi (angles hp).1.1 (by linarith [(angles hp).1.2, Real.pi_pos])
  have pos_axial (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < axial pos :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(angles hp).1.1, Real.pi_pos], (angles hp).1.2⟩
  have pos_sine (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < sine pos :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(angles hp).2.1]) (by linarith [(angles hp).2.2, Real.pi_pos])
  have pos_trig (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < trig pos :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(angles hp).2.1, Real.pi_pos], by linarith [(angles hp).2.2]⟩
  have radius_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ radius pos := (chart_smooth hp).fst.sin
  have axial_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ axial pos := (chart_smooth hp).fst.cos
  have sine_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ sine pos :=
    (contDiffAt_const.mul (chart_smooth hp).snd).sin
  have trig_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ trig pos :=
    (contDiffAt_const.mul (chart_smooth hp).snd).cos
  have odd_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ odd pos := (radius_smooth pos hp).mul (sine_smooth pos hp)
  have strip_smooth (pos : ℝ × ℝ) (hp : pos ∈ chamber) : ContDiffAt ℝ ∞ strip pos := ((radius_smooth pos hp).pow 3).mul (trig_smooth pos hp)
  have rad_ne (point : Input) (hp : point.2 ∈ chamber) : (radius point.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pos_radius _ hp).ne'
  have axial_ne (point : Input) (hp : point.2 ∈ chamber) : (axial point.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pos_axial _ hp).ne'
  have strip_ne (point : Input) (hp : point.2 ∈ chamber) : (strip point.2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 (pos_radius _ hp).ne') (pos_trig _ hp).ne')
  have odd_ne (point : Input) (hp : point.2 ∈ chamber) : (odd point.2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mul_ne_zero (pos_radius _ hp).ne' (pos_sine _ hp).ne')
  have raw := ray_regular data closed
  have jet (axis : Fin 2) := raw.derivAxis angle_open axis
  have hpoint (slot : Fin 4) : Regular chamber (fun point => eval ray point slot) := reg_slot (chart_pullback raw) slot
  have hjet (axis : Fin 2) (slot : Fin 4) : Regular chamber (fun point => eval (fun param => derivAxis axis (ray param)) point slot) :=
    reg_slot (chart_pullback (jet axis)) slot
  have hsecond (first second : Fin 2) (slot : Fin 4) : Regular chamber (fun point => eval
      (fun param => derivAxis first (derivAxis second (ray param))) point slot) :=
    reg_slot (chart_pullback (Regular.derivAxis (family := fun param => derivAxis second (ray param))
      (jet second) angle_open first)) slot
  let columns (point : Input) := rawColumns (ray point.1) (chartPoint point.2).1 (chartPoint point.2).2
  have hcolumns (row : Fin 3) (slot : Fin 4) : Regular chamber (fun point => columns point row slot) := by
    fin_cases row
    · exact hpoint slot
    · exact hjet 0 slot
    · exact reg_div (hjet 1 slot) (spatial_reg radius_smooth) rad_ne
  let normal (point : Input) := exteriorNormal (columns point)
  have hnormal (slot : Fin 4) : Regular chamber (fun point => normal point slot) := reg_normal hcolumns slot
  let weighted (point : Input) := ∑ slot : Fin 4, (if slot = 2 then point.1 else 1) * normal point slot ^ 2
  have hw : Regular chamber weighted := by
    unfold weighted
    apply reg_sum
    intro slot
    apply reg_mul _ (reg_pow (hnormal slot) 2)
    split
    · exact param_reg
    · exact const_reg 1
  let cubic (point : Input) := (∏ index : Fin 3, gap (eval ray point) index) / (strip point.2 : ℂ)
  have hcubic : Regular chamber cubic := reg_div (reg_prod _ (reg_gap hpoint)) (spatial_reg strip_smooth) strip_ne
  let orbit (point : Input) := (∑ index : Fin 3, gap (normal point) index * ∏ other ∈ Finset.univ.erase index,
    gap (eval ray point) other) / (strip point.2 : ℂ)
  have horbit : Regular chamber orbit := reg_div (reg_sum _ (fun idx => reg_mul (reg_gap hnormal idx)
    (reg_prod _ (reg_gap hpoint)))) (spatial_reg strip_smooth) strip_ne
  let ax (point : Input) := eval ray point 2 / (axial point.2 : ℂ)
  have hax : Regular chamber ax := reg_div (hpoint 2) (spatial_reg axial_smooth) axial_ne
  let divider (axis : Fin 2) (point : Input) : ℂ := if axis = 0 then 1 else radius point.2
  have hdivider (axis : Fin 2) : Regular chamber (divider axis) := by
    unfold divider
    split
    · exact const_reg 1
    · exact spatial_reg radius_smooth
  have divider_ne (axis : Fin 2) (point : Input) (hp : point.2 ∈ chamber) : divider axis point ≠ 0 := by
    unfold divider
    split
    · exact one_ne_zero
    · exact rad_ne point hp
  let contraction (point : Input) := ∑ first : Fin 2, ∑ second : Fin 2,
    weightedCofactor (columns point) point.1 first second *
      (∑ slot : Fin 4, normal point slot * eval (fun param => derivAxis first (derivAxis second (ray param))) point slot) /
        divider first point / divider second point
  have hcon : Regular chamber contraction := reg_sum _ (fun first => reg_sum _ (fun second =>
    reg_div (reg_div (reg_mul (reg_weighted_minor hcolumns first second)
      (reg_sum _ (fun slot => reg_mul (hnormal slot) (hsecond first second slot)))) (hdivider first)
        (divider_ne first)) (hdivider second) (divider_ne second)))
  constructor
  · exact reg_div (reg_sub (reg_mul hax (reg_sub (reg_mul hcubic hcon) (reg_mul hw horbit)))
      (reg_div (reg_mul (reg_mul (reg_mul (const_reg 3) hcubic) hw) (hnormal 2)) (spatial_reg axial_smooth) axial_ne))
      (spatial_reg odd_smooth) odd_ne
  · intro sample positive
    let axisFactor (pos : ℝ × ℝ) := (ax ((sample : ℂ),pos)).re
    let wSq (pos : ℝ × ℝ) := (weighted ((sample : ℂ),pos)).re
    let gapFactor (pos : ℝ × ℝ) := (cubic ((sample : ℂ),pos)).re / axisFactor pos ^ 3
    let horizontal (pos : ℝ × ℝ) := ((eval ray ((sample : ℂ),pos) 0).re ^ 2 +
      (eval ray ((sample : ℂ),pos) 1).re ^ 2 + (eval ray ((sample : ℂ),pos) 3).re ^ 2) /
        (pos.1 * axisFactor pos ^ 2)
    have axis_pos (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < axisFactor pos := (positive pos hp).1
    have gap_pos (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < gapFactor pos := (positive pos hp).2.1
    have w_pos (pos : ℝ × ℝ) (hp : pos ∈ chamber) : 0 < wSq pos := (positive pos hp).2.2.1
    have ca : ContinuousOn axisFactor chamber := re_slice_cont hax sample
    have cw : ContinuousOn wSq chamber := re_slice_cont hw sample
    have cg : ContinuousOn gapFactor chamber := (re_slice_cont hcubic sample).div (ca.pow 3)
      (fun pos hp => pow_ne_zero 3 (axis_pos pos hp).ne')
    have coords (slot : Fin 4) := re_slice_cont (hpoint slot) sample
    have ch : ContinuousOn horizontal chamber := (((coords 0).pow 2).add ((coords 1).pow 2) |>.add ((coords 3).pow 2)).div
      (continuous_fst.continuousOn.mul (ca.pow 2)) (fun pos hp => mul_ne_zero hp.1.1.1.ne' (pow_ne_zero 2 (axis_pos pos hp).ne'))
    exact ch.sqrt.div (cg.sqrt.mul (cw.rpow_const (fun pos hp => Or.inl (w_pos pos hp).ne')))
      (fun pos hp => mul_ne_zero (Real.sqrt_pos.mpr (gap_pos pos hp)).ne' (Real.rpow_pos_of_pos (w_pos pos hp) _).ne')

end Cartan.MovingRegularCofactorFields
