import Cartan.Defs

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Cartan.MovingSplineKnots

private def cutPower (degree : ℕ) (value : ℝ) : ℝ := if 0 ≤ value then value ^ degree else 0

private theorem cutPower_deriv (degree : ℕ) (value : ℝ) :
    HasDerivAt (cutPower (degree + 2)) ((degree + 2 : ℕ) * cutPower (degree + 1) value) value := by
  rcases lt_trichotomy value 0 with neg | rfl | pos
  · simp only [cutPower, not_le.mpr neg, ite_false, mul_zero]
    apply (hasDerivAt_const value (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds neg] with arg harg
    simp [cutPower, harg.not_ge]
  · simp only [cutPower, le_refl, ite_true, zero_pow (Nat.succ_ne_zero _), mul_zero]
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      · intro arg harg
        rcases lt_or_eq_of_le (show arg ≤ 0 from harg) with ha | rfl
        · simp [cutPower, ha.not_ge]
        · simp [cutPower]
      · simp [cutPower]
    · have hd := (hasDerivAt_pow (degree + 2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      simp only [Nat.add_one_sub_one, zero_pow (Nat.succ_ne_zero _), mul_zero] at hd
      apply hd.congr
      · intro arg harg
        simp [cutPower, show 0 ≤ arg from harg]
      · simp [cutPower]
  · simp only [cutPower, pos.le, ite_true]
    apply (hasDerivAt_pow (degree + 2) value).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds pos] with arg harg
    simp [cutPower, harg.le]

private theorem cutPower_smooth (order : ℕ) : ∀ degree : ℕ, order < degree → ContDiff ℝ order (cutPower degree) := by
  induction order with
  | zero =>
    intro degree pos
    rw [Nat.cast_zero, contDiff_zero]
    have heq : cutPower degree = fun value : ℝ => (max 0 value) ^ degree := by
      funext value
      by_cases hv : 0 ≤ value
      · simp [cutPower, hv]
      · simp [cutPower, hv, max_eq_left (le_of_not_ge hv), Nat.ne_of_gt pos]
    rw [heq]
    fun_prop
  | succ order induction =>
    rintro (_ | _ | degree) higher
    · omega
    · omega
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun value => (cutPower_deriv degree value).differentiableAt, by simp, ?_⟩
    rw [show deriv (cutPower (degree + 2)) = fun value => ((degree + 2 : ℕ) : ℝ) * cutPower (degree + 1) value from
      funext fun value => (cutPower_deriv degree value).deriv]
    exact contDiff_const.mul (induction _ (by omega))

private def widthWeight (knots : ℕ → ℝ) (center : ℕ) (start width : ℕ) : ℝ :=
  if start ≤ center ∧ center ≤ start + width then
    ∏ offset ∈ Finset.range (width + 1),
      if start + offset = center then 1 else (knots (start + offset) - knots center)⁻¹
  else 0

private theorem weight_drop_last {knots : ℕ → ℝ} {center : ℕ}
    (simple : ∀ index, knots index = knots center → index = center) (start width : ℕ) :
    widthWeight knots center start width =
      (knots (start + (width + 1)) - knots center) * widthWeight knots center start (width + 1) := by
  by_cases last : start + (width + 1) = center
  · have outside : ¬(start ≤ center ∧ center ≤ start + width) := by omega
    simp [widthWeight, last, outside]
  · have same : (start ≤ center ∧ center ≤ start + (width + 1)) ↔ (start ≤ center ∧ center ≤ start + width) := by omega
    have ne : knots (start + (width + 1)) - knots center ≠ 0 := sub_ne_zero.mpr (fun eq => last (simple _ eq))
    by_cases hit : start ≤ center ∧ center ≤ start + width
    · simp only [widthWeight, if_pos hit, if_pos (same.mpr hit)]
      rw [Finset.prod_range_succ _ (width + 1)]
      rw [if_neg last]; field_simp
    · simp only [widthWeight, if_neg hit, if_neg (fun h => hit (same.mp h)), mul_zero]

private theorem weight_drop_first {knots : ℕ → ℝ} {center : ℕ}
    (simple : ∀ index, knots index = knots center → index = center) (start width : ℕ) :
    widthWeight knots center (start + 1) width =
      (knots start - knots center) * widthWeight knots center start (width + 1) := by
  by_cases first : start = center
  · simp [widthWeight, first]
  · have same : (start ≤ center ∧ center ≤ start + (width + 1)) ↔ (start + 1 ≤ center ∧ center ≤ start + 1 + width) := by omega
    have ne : knots start - knots center ≠ 0 := sub_ne_zero.mpr (fun eq => first (simple _ eq))
    by_cases hit : start + 1 ≤ center ∧ center ≤ start + 1 + width
    · simp only [widthWeight, if_pos hit, if_pos (same.mpr hit)]
      rw [Finset.prod_range_succ' _ (width + 1)]
      simp only [Nat.add_zero, if_neg first]
      conv_rhs => enter [2, 1, 2, offset]; rw [show start + (offset + 1) = start + 1 + offset by omega]
      field_simp
    · simp only [widthWeight, if_neg hit, if_neg (fun h => hit (same.mp h)), mul_zero]

private theorem cancel_width {knots : ℕ → ℝ} {center : ℕ} (mono : Monotone knots)
    (simple : ∀ index, knots index = knots center → index = center) (start width : ℕ) (pos : 0 < width) (factor : ℝ) :
    factor / (knots (start + width) - knots start) *
      ((knots (start + width) - knots start) * widthWeight knots center start width) = factor * widthWeight knots center start width := by
  by_cases same : knots (start + width) = knots start
  · have outside : ¬(start ≤ center ∧ center ≤ start + width) := by
      rintro ⟨lower, upper⟩
      have at_start := (mono lower).antisymm (same ▸ mono upper)
      have := simple start at_start
      have := simple (start + width) (same.trans at_start)
      omega
    simp [widthWeight, outside]
  · field_simp [sub_ne_zero.mpr same]

private def recBasis (knots : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, index, value => if knots index ≤ value ∧ value < knots (index + 1) then 1 else 0
  | degree + 1, index, value =>
    (value - knots index) / (knots (index + degree + 1) - knots index) * recBasis knots degree index value +
    (knots (index + degree + 2) - value) / (knots (index + degree + 2) - knots (index + 1)) * recBasis knots degree (index + 1) value

private theorem away_step {left right center : ℝ} (hl : left ≠ center) (hr : right ≠ center) :
    (fun val : ℝ => if left ≤ val ∧ val < right then (1 : ℝ) else 0) =ᶠ[𝓝 center]
    fun _ => if left ≤ center ∧ center < right then 1 else 0 := by
  rcases lt_or_gt_of_ne hl with lo | lo <;> rcases lt_or_gt_of_ne hr with hi | hi
  · filter_upwards [lt_mem_nhds hi] with val hval; simp [hi.not_gt, hval.not_gt]
  · filter_upwards [lt_mem_nhds lo, gt_mem_nhds hi] with val hv hw; simp [lo.le, hi, hv.le, hw]
  · filter_upwards [gt_mem_nhds lo] with val hv; simp [lo.not_ge, hv.not_ge]
  · filter_upwards [gt_mem_nhds lo] with val hv; simp [lo.not_ge, hv.not_ge]

private theorem recBasis_germ {knots : ℕ → ℝ} {center : ℕ} (mono : Monotone knots)
    (simple : ∀ index, knots index = knots center → index = center) (degree start : ℕ) :
    ∃ regular : ℝ → ℝ, ContDiff ℝ ∞ regular ∧ recBasis knots degree start =ᶠ[𝓝 (knots center)]
      fun val => regular val + (knots (start + degree + 1) - knots start) * widthWeight knots center start (degree + 1) *
        cutPower degree (val - knots center) := by
  induction degree generalizing start with
  | zero =>
    by_cases left : start = center
    · subst start
      have right : center + 1 ≠ center := by omega
      have gt : knots center < knots (center + 1) := (mono (by omega)).lt_of_ne fun eq => right (simple _ eq.symm)
      refine ⟨fun _ => 0, contDiff_const, ?_⟩
      filter_upwards [gt_mem_nhds gt] with val hv
      simp [recBasis, widthWeight, cutPower, Finset.prod_range_succ, hv, sub_nonneg, sub_ne_zero.mpr gt.ne']
    · by_cases right : start + 1 = center
      · have lt : knots start < knots center := (mono (by omega)).lt_of_ne fun eq => left (simple _ eq)
        refine ⟨fun _ => 1, contDiff_const, ?_⟩
        filter_upwards [lt_mem_nhds lt] with val hv
        have diff : knots start - knots center ≠ 0 := sub_ne_zero.mpr lt.ne
        have diff' : knots center - knots start = -(knots start - knots center) := by ring
        have coeff : (knots (start + 0 + 1) - knots start) * widthWeight knots center start (0 + 1) = -1 := by
          simp [widthWeight, Finset.prod_range_succ, right, left, show start ≤ center by omega]
          rw [diff', neg_mul, mul_inv_cancel₀ diff]
        rw [coeff]
        by_cases side : val < knots center
        · simp [recBasis, cutPower, right, hv.le, side, sub_nonneg, side.not_ge]
        · simp [recBasis, cutPower, right, hv.le, side, sub_nonneg, le_of_not_gt side]
      · have outside : ¬(start ≤ center ∧ center ≤ start + 1) := by omega
        refine ⟨fun _ => if knots start ≤ knots center ∧ knots center < knots (start + 1) then 1 else 0, contDiff_const, ?_⟩
        simpa [recBasis, widthWeight, outside] using away_step (fun heq => left (simple _ heq)) (fun heq => right (simple _ heq))
  | succ degree previous =>
    obtain ⟨low, lowReg, lowEq⟩ := previous start
    obtain ⟨high, highReg, highEq⟩ := previous (start + 1)
    let lower (val : ℝ) := (val - knots start) / (knots (start + degree + 1) - knots start)
    let upper (val : ℝ) := (knots (start + degree + 2) - val) / (knots (start + degree + 2) - knots (start + 1))
    refine ⟨fun val => lower val * low val + upper val * high val, ?_, ?_⟩
    · dsimp [upper, lower]; fun_prop
    · filter_upwards [lowEq, highEq] with val lo hi
      rw [recBasis, lo, hi]
      dsimp only [lower, upper]
      have cl := cancel_width mono simple start (degree + 1) (by omega) (val - knots start)
      have cr := cancel_width mono simple (start + 1) (degree + 1) (by omega) (knots (start + degree + 2) - val)
      have wl := weight_drop_last simple start (degree + 1)
      have wr := weight_drop_first simple start (degree + 1)
      simp only [show start + 1 + degree + 1 = start + degree + 2 by omega,
        show start + 1 + (degree + 1) = start + degree + 2 by omega,
        show start + (degree + 1) = start + degree + 1 by omega,
        show start + (degree + 1 + 1) = start + degree + 2 by omega] at cl cr wl wr ⊢
      simp only [mul_add, ← mul_assoc] at cl cr ⊢
      rw [cl, cr, wl, wr]
      by_cases side : 0 ≤ val - knots center <;> simp [cutPower, side, pow_succ] <;> ring

private theorem recBasis_away {knots : ℕ → ℝ} {center : ℝ} (away : ∀ index, knots index ≠ center)
    (degree start : ℕ) : ContDiffAt ℝ ∞ (recBasis knots degree start) center := by
  induction degree generalizing start with
  | zero => exact contDiffAt_const.congr_of_eventuallyEq (away_step (away start) (away _))
  | succ degree previous =>
    change ContDiffAt ℝ ∞ (fun val => _ * recBasis knots degree start val + _ * recBasis knots degree (start + 1) val) center
    apply ContDiffAt.add <;> apply ContDiffAt.mul
    · fun_prop
    · apply previous
    · fun_prop
    · apply previous

private theorem recBasis_eq (spans degree index : ℕ) : recBasis (clampedKnot spans) degree index = splinePiece spans degree index := by
  induction degree generalizing index with
  | zero => rfl
  | succ degree previous => funext val; simp only [recBasis, splinePiece, previous]

private def phase (spans index : ℕ) := (min spans (index - 13) : ℕ) * Real.pi / spans

private theorem phase_mem {spans : ℕ} (hpos : 0 < spans) (index : ℕ) : phase spans index ∈ Icc 0 Real.pi := by
  have pos : (0 : ℝ) < spans := by exact_mod_cast hpos
  have le : ((min spans (index - 13) : ℕ) : ℝ) ≤ spans := by exact_mod_cast min_le_left spans (index - 13)
  exact ⟨by dsimp [phase]; positivity, (div_le_iff₀ pos).2 (by nlinarith [Real.pi_pos])⟩

private theorem knot_mono {spans : ℕ} (pos : 0 < spans) : Monotone (clampedKnot spans) := by
  intro first second le
  have hl : phase spans first ≤ phase spans second := by
    unfold phase
    gcongr
  have := Real.strictAntiOn_cos.antitoneOn (phase_mem pos first) (phase_mem pos second) hl
  change (1 - Real.cos (phase spans first)) / 2 ≤ (1 - Real.cos (phase spans second)) / 2
  linarith

private theorem knot_simple {spans center : ℕ} (pos : 0 < spans) (interior : clampedKnot spans center ∈ Ioo 0 1)
    (index : ℕ) (eq : clampedKnot spans index = clampedKnot spans center) : index = center := by
  have hp : (0 : ℝ) < spans := by exact_mod_cast pos
  change (1 - Real.cos (phase spans index)) / 2 = (1 - Real.cos (phase spans center)) / 2 at eq
  have angles_eq := Real.strictAntiOn_cos.injOn (phase_mem pos index) (phase_mem pos center) (by linarith : Real.cos (phase spans index) = Real.cos (phase spans center))
  have same_min : min spans (index - 13) = min spans (center - 13) := by
    dsimp [phase] at angles_eq
    have := (div_left_inj' hp.ne').1 angles_eq
    exact_mod_cast (mul_left_inj' Real.pi_ne_zero).1 this
  have nonzero : min spans (center - 13) ≠ 0 := by
    intro heq
    have := interior.1
    simp [clampedKnot, heq] at this
  have nonlast : min spans (center - 13) ≠ spans := by
    intro heq
    have := interior.2
    simp [clampedKnot, heq, hp.ne', mul_div_cancel_left₀] at this
  omega

theorem splinePiece_contDiffAt {spans : ℕ} (pos : 0 < spans) {value : ℝ} (interior : value ∈ Ioo 0 1)
    {order degree : ℕ} (below : order < degree) (index : ℕ) : ContDiffAt ℝ order (splinePiece spans degree index) value := by
  rw [← recBasis_eq]
  by_cases hit : ∃ center, clampedKnot spans center = value
  · obtain ⟨center, rfl⟩ := hit
    obtain ⟨regular, smooth, eq⟩ := recBasis_germ (knot_mono pos) (knot_simple pos interior) degree index
    apply ContDiffAt.congr_of_eventuallyEq _ eq
    apply (smooth.contDiffAt.of_le (by simp)).add
    apply contDiffAt_const.mul
    exact (cutPower_smooth order degree below).contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
  · exact (recBasis_away (not_exists.mp hit) degree index).of_le (by simp)

theorem basisSpline_contDiffAt {spans : ℕ} (pos : 0 < spans) {value : ℝ} (interior : value ∈ Ioo 0 1)
    (index : Fin (spans + 13)) : ContDiffAt ℝ 12 (basisSpline index) value := by
  apply (splinePiece_contDiffAt pos interior (order := 12) (degree := 13) (by decide) index.val).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds interior.2] with val hv
  simp [basisSpline, hv.ne]

end Cartan.MovingSplineKnots
