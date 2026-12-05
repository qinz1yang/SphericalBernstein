import Cartan.Defs

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.ClampedSplineInteriorJets

private def cutPower (center : ℝ) (degree : ℕ) (arg : ℝ) : ℝ :=
  if center ≤ arg then (arg - center) ^ degree else 0

private theorem cutPower_deriv (center : ℝ) (order : ℕ) (arg : ℝ) :
    HasDerivAt (cutPower center (order + 2))
      ((order + 2 : ℕ) * cutPower center (order + 1) arg) arg := by
  have polynomial (base : ℝ) := ((hasDerivAt_id base).sub_const center).pow (order + 2)
  rcases lt_trichotomy arg center with before | rfl | after
  · simp only [cutPower, if_neg before.not_ge, mul_zero]
    apply (hasDerivAt_const arg (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds before] with nearby hn using if_neg hn.not_ge
  · have rightSide : HasDerivWithinAt (cutPower arg (order + 2)) 0 (Ici arg) arg := by
      have slope : HasDerivAt (fun y : ℝ => (y - arg) ^ (order + 2)) 0 arg := by
        simpa [Pi.pow_def] using polynomial arg
      exact (slope.hasDerivWithinAt (s := Ici arg)).congr_of_mem (fun y hy => if_pos hy) (self_mem_Ici)
    have leftSide : HasDerivWithinAt (cutPower arg (order + 2)) 0 (Iic arg) arg := by
      apply ((hasDerivAt_const arg (0 : ℝ)).hasDerivWithinAt (s := Iic arg)).congr_of_mem _ self_mem_Iic
      intro y hy
      rcases lt_or_eq_of_le (show y ≤ arg from hy) with before | rfl
      · exact if_neg before.not_ge
      · simp [cutPower]
    simpa [cutPower] using leftSide.union rightSide
  · simp only [cutPower, if_pos after.le]
    apply (show HasDerivAt (fun y : ℝ => (y - center) ^ (order + 2)) _ arg from
      by simpa [Pi.pow_def] using polynomial arg).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds after] with nearby hn using if_pos hn.le

private theorem cutPower_regular (center : ℝ) (order : ℕ) :
    ContDiff ℝ (order : ℕ) (cutPower center (order + 1)) := by
  induction order with
  | zero =>
    have eqn : cutPower center 1 = fun y => max (y - center) 0 := by
      funext y
      by_cases side : center ≤ y
      · simp [cutPower, side, max_eq_left (sub_nonneg.mpr side)]
      · simp [cutPower, side, max_eq_right (sub_nonpos.mpr (le_of_not_ge side))]
    rw [eqn]; simpa using (continuous_id.sub continuous_const).max (continuous_const (y := (0 : ℝ)))
  | succ order ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun y => (cutPower_deriv center order y).differentiableAt, by simp, ?_⟩
    have eqn : deriv (cutPower center (order + 2)) = fun y =>
        ((order + 2 : ℕ) : ℝ) * cutPower center (order + 1) y :=
      funext fun y => (cutPower_deriv center order y).deriv
    rw [eqn]; exact contDiff_const.mul ih

private def prefixProduct (knots : ℕ → ℝ) (pivot count : ℕ) :=
  ∏ idx ∈ Finset.range count, if idx = pivot then 1 else knots idx - knots pivot

private def weight (knots : ℕ → ℝ) (pivot left right : ℕ) : ℝ :=
  if left ≤ pivot ∧ pivot ≤ right then prefixProduct knots pivot left / prefixProduct knots pivot (right + 1) else 0

section Knot

variable {knots : ℕ → ℝ} {pivot : ℕ}

private theorem prefix_ne (simple : ∀ idx, knots idx = knots pivot → idx = pivot) (count : ℕ) :
    prefixProduct knots pivot count ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro idx _
  split_ifs with equal
  · norm_num
  · exact sub_ne_zero.mpr (fun eqn => equal (simple idx eqn))

private theorem weight_right (simple : ∀ idx, knots idx = knots pivot → idx = pivot)
    (left right : ℕ) : weight knots pivot left right =
      weight knots pivot left (right + 1) * (knots (right + 1) - knots pivot) := by
  by_cases last : right + 1 = pivot
  · have outside : ¬(left ≤ pivot ∧ pivot ≤ right) := by omega
    simp [weight, outside, last]
  · have same : (left ≤ pivot ∧ pivot ≤ right + 1) ↔ left ≤ pivot ∧ pivot ≤ right := by omega
    unfold weight; rw [if_congr same rfl rfl]
    split_ifs with inside
    · have extend : prefixProduct knots pivot (right + 1 + 1) = prefixProduct knots pivot (right + 1) *
            (knots (right + 1) - knots pivot) := by rw [prefixProduct, Finset.prod_range_succ]; simp [prefixProduct, last]
      rw [extend]; field_simp [prefix_ne simple, sub_ne_zero.mpr (fun eqn => last (simple _ eqn))]
    · simp

private theorem weight_left (simple : ∀ idx, knots idx = knots pivot → idx = pivot)
    (left right : ℕ) : weight knots pivot (left + 1) right =
      weight knots pivot left right * (knots left - knots pivot) := by
  by_cases first : left = pivot
  · subst left; simp [weight]
  · have same : (left + 1 ≤ pivot ∧ pivot ≤ right) ↔ left ≤ pivot ∧ pivot ≤ right := by omega
    unfold weight; rw [if_congr same rfl rfl]
    split_ifs with inside
    · have extend : prefixProduct knots pivot (left + 1) = prefixProduct knots pivot left * (knots left - knots pivot) :=
        by simp [prefixProduct, Finset.prod_range_succ, first]
      rw [extend]; ring
    · simp

private theorem weight_single (simple : ∀ idx, knots idx = knots pivot → idx = pivot) (idx : ℕ) :
    weight knots pivot idx idx = if idx = pivot then 1 else 0 := by
  by_cases same : idx = pivot
  · subst idx
    have extend : prefixProduct knots pivot (pivot + 1) = prefixProduct knots pivot pivot := by
      simp [prefixProduct, Finset.prod_range_succ]
    simp [weight, extend, prefix_ne simple]
  · have out : ¬ (idx ≤ pivot ∧ pivot ≤ idx) := by omega
    simp [weight, same, out]

private theorem cancel_width (mono : Monotone knots) (simple : ∀ idx, knots idx = knots pivot → idx = pivot)
    {left right : ℕ} (order : left < right) (val : ℝ) :
    val / (knots right - knots left) * ((knots right - knots left) * weight knots pivot left right) =
      val * weight knots pivot left right := by
  by_cases zero : knots right - knots left = 0
  · have outside : ¬ (left ≤ pivot ∧ pivot ≤ right) := by
      rintro ⟨lower, upper⟩
      have first := mono lower
      have second := mono upper
      have leftEq := simple left (by linarith)
      have rightEq := simple right (by linarith)
      omega
    simp [weight, outside]
  · field_simp

private theorem step_germ (simple : ∀ idx, knots idx = knots pivot → idx = pivot) (idx : ℕ) :
    ∃ offset : ℝ, ∀ᶠ y in 𝓝 (knots pivot), (if knots idx ≤ y then (1 : ℝ) else 0) =
      offset + weight knots pivot idx idx * cutPower (knots pivot) 0 y := by
  rw [weight_single simple]
  rcases lt_trichotomy (knots idx) (knots pivot) with before | same | after
  · have different : idx ≠ pivot := fun eqn => before.ne (congrArg knots eqn)
    refine ⟨1, ?_⟩
    filter_upwards [lt_mem_nhds before] with y hy; simp [hy.le, different]
  · obtain rfl := simple _ same
    refine ⟨0, ?_⟩
    filter_upwards with y; simp [cutPower]
  · have different : idx ≠ pivot := fun eqn => after.ne' (congrArg knots eqn)
    refine ⟨0, ?_⟩
    filter_upwards [gt_mem_nhds after] with y hy; simp [hy.not_ge, different]

end Knot

private def band (knots : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, idx, y => if knots idx ≤ y ∧ y < knots (idx+1) then 1 else 0
  | degree+1, idx, y => (y - knots idx) / (knots (idx+degree+1) - knots idx) * band knots degree idx y +
      (knots (idx+degree+2) - y) / (knots (idx+degree+2) - knots (idx+1)) * band knots degree (idx+1) y

private theorem band_germ {knots : ℕ → ℝ} {pivot : ℕ} (mono : Monotone knots)
    (simple : ∀ idx, knots idx = knots pivot → idx = pivot) (degree idx : ℕ) :
    ∃ regular : ℝ → ℝ, ContDiff ℝ ∞ regular ∧ ∀ᶠ y in 𝓝 (knots pivot),
      band knots degree idx y = regular y + (knots (idx+degree+1) - knots idx) *
        weight knots pivot idx (idx+degree+1) * cutPower (knots pivot) degree y := by
  induction degree generalizing idx with
  | zero =>
    obtain ⟨left, eqL⟩ := step_germ simple idx
    obtain ⟨right, eqR⟩ := step_germ simple (idx+1)
    refine ⟨fun _ => left - right, contDiff_const, ?_⟩
    filter_upwards [eqL, eqR] with y hyL hyR
    have indicator : band knots 0 idx y = (if knots idx ≤ y then (1 : ℝ) else 0) -
        (if knots (idx+1) ≤ y then 1 else 0) := by
      have sorted := mono (Nat.le_succ idx)
      simp only [band]; split_ifs <;> norm_num <;> grind
    rw [indicator, hyL, hyR, weight_right simple idx idx, weight_left simple idx (idx+1)]
    simp only [Nat.add_zero]; ring
  | succ degree ih =>
    obtain ⟨left, regL, eqL⟩ := ih idx
    obtain ⟨right, regR, eqR⟩ := ih (idx+1)
    let last := idx + degree + 2
    let mid := idx + degree + 1
    let scaleL := fun y => (y - knots idx) / (knots mid - knots idx)
    let scaleR := fun y => (knots last - y) / (knots last - knots (idx+1))
    refine ⟨fun y => scaleL y * left y + scaleR y * right y, ?_, ?_⟩
    · dsimp [scaleL, scaleR]; fun_prop
    filter_upwards [eqL, eqR] with y hyL hyR
    have renumber : idx + 1 + degree + 1 = last := by dsimp [last]; omega
    rw [renumber] at hyR
    change scaleL y * band knots degree idx y + scaleR y * band knots degree (idx+1) y =
      scaleL y * left y + scaleR y * right y + (knots last - knots idx) *
        weight knots pivot idx last * cutPower (knots pivot) (degree+1) y
    rw [hyL, hyR]
    have cancelL := cancel_width mono simple (left := idx) (right := mid) (by dsimp [mid]; omega) (y-knots idx)
    have cancelR := cancel_width mono simple (left := idx+1) (right := last) (by dsimp [last]; omega) (knots last-y)
    change scaleL y * _ = _ at cancelL
    change scaleR y * _ = _ at cancelR
    have grow : cutPower (knots pivot) (degree + 1) y = (y - knots pivot) * cutPower (knots pivot) degree y := by
      simp only [cutPower]; split_ifs <;> ring
    rw [grow, mul_add, mul_add (scaleR y), ← mul_assoc (scaleL y) _ (cutPower ..),
      ← mul_assoc (scaleR y) _ (cutPower ..), cancelL, cancelR,
      weight_right simple idx mid, weight_left simple idx last]
    change _ = _ + (knots last - knots idx) * weight knots pivot idx last * _
    dsimp only [mid, last] at *; ring

private theorem off_knots {knots : ℕ → ℝ} {arg : ℝ} (away : ∀ idx, knots idx ≠ arg) (degree idx : ℕ) :
    ContDiffAt ℝ ∞ (band knots degree idx) arg := by
  induction degree generalizing idx with
  | zero =>
    have step (idx : ℕ) : ∀ᶠ y in 𝓝 arg, (knots idx ≤ y ↔ knots idx ≤ arg) := by
      rcases lt_or_gt_of_ne (away idx) with before | after
      · filter_upwards [lt_mem_nhds before] with y hy; simp [hy.le, before.le]
      · filter_upwards [gt_mem_nhds after] with y hy; simp [hy.not_ge, after.not_ge]
    apply (contDiffAt_const (c := band knots 0 idx arg)).congr_of_eventuallyEq
    filter_upwards [step idx, step (idx+1)] with y hyL hyR
    simp only [band, ← not_le, hyL, hyR]
  | succ degree ih =>
    change ContDiffAt ℝ ∞ (fun y => _ / _ * band knots degree idx y + _ / _ * band knots degree (idx+1) y) arg
    have left := ih idx; have right := ih (idx + 1); fun_prop

private theorem spline_eq (spans degree idx : ℕ) : splinePiece spans degree idx = band (clampedKnot spans) degree idx := by
  induction degree generalizing idx with
  | zero => rfl
  | succ degree ih => funext y; simp only [splinePiece, band, ih]

private def angle (spans idx : ℕ) := ((min spans (idx - 13) : ℕ) : ℝ) * Real.pi / spans

private theorem angle_in {spans : ℕ} (positive : 0 < spans) (idx : ℕ) : angle spans idx ∈ Icc 0 Real.pi := by
  have cap : ((min spans (idx-13) : ℕ) : ℝ) ≤ spans := by exact_mod_cast min_le_left spans (idx-13)
  have pos : (0 : ℝ) < spans := by exact_mod_cast positive
  exact ⟨by unfold angle; positivity, (div_le_iff₀ pos).2 (by nlinarith [Real.pi_pos])⟩

private theorem knot_mono {spans : ℕ} (positive : 0 < spans) : Monotone (clampedKnot spans) := by
  intro first second ordered
  have angles : angle spans first ≤ angle spans second := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast min_le_min_left spans (Nat.sub_le_sub_right ordered 13)
  have cosines := Real.strictAntiOn_cos.antitoneOn (angle_in positive first) (angle_in positive second) angles
  change (1 - Real.cos (angle spans first)) / 2 ≤ (1 - Real.cos (angle spans second)) / 2
  linarith

private theorem knot_simple {spans pivot : ℕ} (positive : 0 < spans)
    (interior : clampedKnot spans pivot ∈ Ioo 0 1) (idx : ℕ)
    (equal : clampedKnot spans idx = clampedKnot spans pivot) : idx = pivot := by
  have pos : (0 : ℝ) < spans := by exact_mod_cast positive
  change (1 - Real.cos (angle spans idx)) / 2 = (1 - Real.cos (angle spans pivot)) / 2 at equal
  have arguments := Real.strictAntiOn_cos.injOn (angle_in positive idx) (angle_in positive pivot)
    (show Real.cos (angle spans idx) = Real.cos (angle spans pivot) by linarith)
  have count : min spans (idx-13) = min spans (pivot-13) := by
    unfold angle at arguments
    exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj' pos.ne').mp arguments))
  have lower : 0 < min spans (pivot-13) := by
    by_contra! zero
    have eqn : min spans (pivot-13) = 0 := by omega
    have := interior.1; simp [clampedKnot, eqn] at this
  have upper : min spans (pivot-13) < spans := by
    by_contra! full
    have eqn : min spans (pivot-13) = spans := by omega
    have := interior.2
    simp [clampedKnot, eqn, mul_div_cancel_left₀ _ pos.ne'] at this
  omega

theorem basisSpline_contDiffAt {spans : ℕ} (positive : 0 < spans) (idx : Fin (spans+13))
    {arg : ℝ} (interior : arg ∈ Ioo 0 1) : ContDiffAt ℝ 12 (basisSpline idx) arg := by
  apply ContDiffAt.congr_of_eventuallyEq (f := splinePiece spans 13 idx.val)
  · rw [spline_eq]
    by_cases atKnot : ∃ pivot, clampedKnot spans pivot = arg
    · obtain ⟨pivot, rfl⟩ := atKnot
      obtain ⟨regular, smooth, eqn⟩ := band_germ (knot_mono positive) (knot_simple positive interior) 13 idx.val
      apply ContDiffAt.congr_of_eventuallyEq _ eqn
      exact (smooth.contDiffAt.of_le (by norm_num)).add (contDiffAt_const.mul
        (cutPower_regular (clampedKnot spans pivot) 12).contDiffAt)
    · push Not at atKnot
      exact (off_knots atKnot 13 idx.val).of_le (by norm_num)
  · filter_upwards [gt_mem_nhds interior.2] with y hy using if_neg hy.ne

end Cartan.ClampedSplineInteriorJets
