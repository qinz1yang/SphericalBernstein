import Cartan.Lib.FaceWeightedInterval

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.FacePowerMeans

structure Axis where
  reverse : Bool
  power : ℕ

def Axis.weight (axis : Axis) (point : ℝ) :=
  if axis.reverse then (1 - point) ^ axis.power else point ^ axis.power

def Axis.factor (axis : Axis) : ℝ := (axis.power : ℝ) + 1

def Axis.mass (axis : Axis) := axis.factor⁻¹

def Axis.avg (axis : Axis) (field : ℝ → ℝ) :=
  axis.factor * ∫ point in (0 : ℝ)..1, axis.weight point * field point

theorem Axis.factor_pos (axis : Axis) : 0 < axis.factor := by unfold factor; positivity

theorem Axis.weight_continuous (axis : Axis) : Continuous axis.weight := by
  unfold weight
  split_ifs <;> fun_prop

theorem Axis.weight_nonneg (axis : Axis) {point : ℝ} (inside : point ∈ Icc 0 1) :
    0 ≤ axis.weight point := by
  have left := inside.1
  have right := sub_nonneg.mpr inside.2
  unfold weight
  split_ifs <;> positivity

def primitive (axis : Axis) (point : ℝ) :=
  if axis.reverse then -(1 - point) ^ (axis.power + 1) / axis.factor else
    point ^ (axis.power + 1) / axis.factor

theorem primitive_deriv (axis : Axis) (point : ℝ) :
    HasDerivAt (primitive axis) (axis.weight point) point := by
  have nonzero := axis.factor_pos.ne'
  rcases axis with ⟨flag, power⟩
  cases flag
  · have deriv := ((hasDerivAt_id point).pow (power+1)).div_const ((power : ℝ) + 1)
    unfold primitive
    convert deriv using 1 <;> simp [Axis.weight, Axis.factor] <;> field_simp
  · have deriv := ((((hasDerivAt_id point).const_sub 1).pow (power+1)).neg).div_const ((power : ℝ) + 1)
    unfold primitive
    convert deriv using 1 <;> simp [Axis.weight, Axis.factor] <;> field_simp

theorem Axis.integral_weight (axis : Axis) : (∫ point in (0 : ℝ)..1, axis.weight point) = axis.mass := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun point _ => primitive_deriv axis point)
    (axis.weight_continuous.intervalIntegrable ..)]
  rcases axis with ⟨flag, power⟩
  cases flag <;> simp [primitive, mass, div_eq_mul_inv]

theorem Axis.avg_const (axis : Axis) (value : ℝ) : axis.avg (fun _ => value) = value := by
  simp [avg, intervalIntegral.integral_mul_const, axis.integral_weight, mass,
    axis.factor_pos.ne']

theorem Axis.avg_const_mul (axis : Axis) (scalar : ℝ) (field : ℝ → ℝ) :
    axis.avg (fun point => scalar * field point) = scalar * axis.avg field := by
  unfold avg
  simp_rw [mul_left_comm (axis.weight _) scalar, intervalIntegral.integral_const_mul]
  ring

theorem Axis.avg_add (axis : Axis) {first second : ℝ → ℝ} (hfirst : Continuous first)
    (hsecond : Continuous second) :
    axis.avg (fun point => first point + second point) = axis.avg first + axis.avg second := by
  simp only [avg, mul_add, intervalIntegral.integral_add (f := fun t => axis.weight t * first t)
    (g := fun t => axis.weight t * second t) (axis.weight_continuous.mul hfirst |>.intervalIntegrable ..)
    (axis.weight_continuous.mul hsecond |>.intervalIntegrable ..)]

theorem Axis.avg_sub (axis : Axis) {first second : ℝ → ℝ} (hfirst : Continuous first)
    (hsecond : Continuous second) :
    axis.avg (fun point => first point - second point) = axis.avg first - axis.avg second := by
  simp only [avg, mul_sub, intervalIntegral.integral_sub (f := fun t => axis.weight t * first t)
    (g := fun t => axis.weight t * second t) (axis.weight_continuous.mul hfirst |>.intervalIntegrable ..)
    (axis.weight_continuous.mul hsecond |>.intervalIntegrable ..)]

theorem Axis.avg_le (axis : Axis) {first second : ℝ → ℝ} (hfirst : Continuous first)
    (hsecond : Continuous second) (bound : ∀ point ∈ Icc 0 1, first point ≤ second point) :
    axis.avg first ≤ axis.avg second := by
  apply mul_le_mul_of_nonneg_left _ axis.factor_pos.le
  exact intervalIntegral.integral_mono_on zero_le_one ((axis.weight_continuous.mul hfirst).intervalIntegrable ..)
    ((axis.weight_continuous.mul hsecond).intervalIntegrable ..)
    (fun point inside => mul_le_mul_of_nonneg_left (bound point inside) (axis.weight_nonneg inside))

theorem Axis.square_expansion (axis : Axis) {field : ℝ → ℝ} (hf : Continuous field) (center : ℝ) :
    axis.avg (fun point => (field point - center) ^ 2) =
      axis.avg (fun point => field point ^ 2) - 2 * center * axis.avg field + center ^ 2 := by
  unfold avg
  rw [FaceWeightedInterval.integral_centered_square axis.weight_continuous hf, axis.integral_weight]
  unfold mass
  field_simp [axis.factor_pos.ne']

theorem Axis.le_square_avg (axis : Axis) {field : ℝ → ℝ} (hf : Continuous field) :
    (axis.avg field) ^ 2 ≤ axis.avg (fun point => field point ^ 2) := by
  have bound := axis.avg_le (first := fun _ => 0) (second := fun point => (field point - axis.avg field)^2)
    continuous_const ((hf.sub continuous_const).pow 2) (fun _ _ => sq_nonneg _)
  rw [axis.avg_const, axis.square_expansion hf] at bound
  linarith

theorem Axis.mean_minimizes (axis : Axis) {field : ℝ → ℝ} (hf : Continuous field) (center : ℝ) :
    axis.avg (fun point => (field point - axis.avg field) ^ 2) ≤
      axis.avg (fun point => (field point - center) ^ 2) := by
  rw [axis.square_expansion hf, axis.square_expansion hf]
  nlinarith [sq_nonneg (center - axis.avg field)]

def Axis.anchor (axis : Axis) : ℝ := if axis.reverse then 0 else 1

theorem Axis.anchored (axis : Axis) {field : ℝ → ℝ} (hf : ContDiff ℝ 1 field) :
    axis.avg (fun point => (field point - field axis.anchor) ^ 2) ≤
      axis.avg (fun point => (deriv field point) ^ 2) / 2 := by
  have main : (∫ point in (0 : ℝ)..1, axis.weight point * (field point - field axis.anchor) ^ 2) ≤
      (∫ point in (0 : ℝ)..1, axis.weight point * deriv field point ^ 2) / 2 := by
    cases side : axis.reverse
    · simp only [anchor, side, Bool.false_eq_true, ↓reduceIte]
      apply FaceWeightedInterval.monotone_weight_anchor axis.weight_continuous (fun _ => axis.weight_nonneg) _ hf
      intro first left second _ ordered
      simpa [weight, side] using pow_le_pow_left₀ left.1 ordered axis.power
    · simp only [anchor, side, ↓reduceIte]
      apply FaceWeightedInterval.antitone_weight_anchor axis.weight_continuous (fun _ => axis.weight_nonneg) _ hf
      intro first _ second right ordered
      simpa [weight, side] using pow_le_pow_left₀ (sub_nonneg.mpr right.2) (sub_le_sub_left ordered 1) axis.power
  unfold avg
  linarith [mul_le_mul_of_nonneg_left main axis.factor_pos.le]

theorem Axis.average_param {field : Field ℝ} (axis : Axis) (hf : Continuous field.uncurry) :
    Continuous (fun point => axis.avg (field point)) := by
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (axis.weight_continuous.comp continuous_snd).mul hf

theorem Axis.endpoint_moment (axis : Axis) {field : ℝ → ℝ} (hf : ContDiff ℝ 1 field) :
    axis.avg (fun point => ((if axis.reverse then point-1 else point) / axis.factor) * deriv field point) =
      field axis.anchor - axis.avg field := by
  have hd := hf.continuous_deriv (by decide)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun point _ => primitive_deriv axis point)
    (fun point _ => (hf.differentiable (by decide) point).hasDerivAt)
    (axis.weight_continuous.intervalIntegrable ..) (hd.intervalIntegrable ..)
  have product (point : ℝ) : axis.weight point * (((if axis.reverse then point-1 else point) / axis.factor) * deriv field point) =
      primitive axis point * deriv field point := by
    unfold weight primitive
    split_ifs <;> simp only [pow_succ] <;> ring
  simp only [avg, product, ibp]
  have nz := axis.factor_pos.ne'
  cases side : axis.reverse <;> simp [primitive, anchor, side] <;> field_simp [nz]

theorem Axis.left_moment (axis : Axis) (eligible : axis.reverse = true ∨ axis.power = 0)
    {field : ℝ → ℝ} (hf : ContDiff ℝ 1 field) :
    axis.avg (fun point => ((point-1) / axis.factor) * deriv field point) = field 0 - axis.avg field := by
  rcases axis with ⟨flag, power⟩
  have moment := (Axis.mk true power).endpoint_moment hf
  cases flag <;> simp [Axis.avg, Axis.weight, Axis.anchor, Axis.factor] at eligible moment ⊢
  · simpa [eligible] using moment
  · exact moment

theorem Axis.right_moment (axis : Axis) (eligible : axis.reverse = false ∨ axis.power = 0)
    {field : ℝ → ℝ} (hf : ContDiff ℝ 1 field) :
    axis.avg (fun point => (point / axis.factor) * deriv field point) = field 1 - axis.avg field := by
  rcases axis with ⟨flag, power⟩
  have moment := (Axis.mk false power).endpoint_moment hf
  cases flag <;> simp [Axis.avg, Axis.weight, Axis.anchor, Axis.factor] at eligible moment ⊢
  · exact moment
  · simpa [eligible] using moment

end Cartan.FacePowerMeans
