import Cartan.Lib.AngularProductCylinder

noncomputable section

open Real

namespace Cartan.AngularCylinder

variable {size : ℕ}

def timeAxis : Point size := (1, 0)

@[simp] theorem dot_add_left (first second vec : Point size) :
    pairing (first + second) vec = pairing first vec + pairing second vec := by
  simp [pairing, inner_add_left]; ring

@[simp] theorem dot_sub_left (first second vec : Point size) :
    pairing (first - second) vec = pairing first vec - pairing second vec := by
  simp [pairing, inner_sub_left]; ring

@[simp] theorem dot_smul_left (scalar : ℝ) (first second : Point size) :
    pairing (scalar • first) second = scalar * pairing first second := by
  simp [pairing, real_inner_smul_left]; ring

theorem dot_comm (first second : Point size) : pairing first second = pairing second first := by
  simp [pairing, real_inner_comm second.2 first.2, mul_comm]

@[simp] theorem dot_add_right (vec first second : Point size) :
    pairing vec (first + second) = pairing vec first + pairing vec second := by simp [dot_comm vec]

@[simp] theorem dot_sub_right (vec first second : Point size) :
    pairing vec (first - second) = pairing vec first - pairing vec second := by simp [dot_comm vec]

@[simp] theorem dot_smul_right (scalar : ℝ) (first second : Point size) :
    pairing first (scalar • second) = scalar * pairing first second := by simp [dot_comm first]

@[simp] theorem dot_timeAxis (vec : Point size) : pairing timeAxis vec = vec.1 := by simp [pairing, timeAxis]
@[simp] theorem dot_timeAxis_right (vec : Point size) : pairing vec timeAxis = vec.1 := by simp [dot_comm vec]

theorem dot_self (vec : Point size) : pairing vec vec = vec.1 ^ 2 + ‖vec.2‖ ^ 2 := by
  simp [pairing, real_inner_self_eq_norm_sq, pow_two]

theorem length_sq (vec : Point size) : length vec ^ 2 = pairing vec vec :=
  Real.sq_sqrt (by rw [dot_self]; positivity)

theorem length_nonneg (vec : Point size) : 0 ≤ length vec := Real.sqrt_nonneg _

theorem eq_zero_of_dot_self {vec : Point size} (hz : pairing vec vec = 0) : vec = 0 := by
  rw [dot_self] at hz
  apply Prod.ext
  · change vec.1 = 0
    nlinarith [sq_nonneg ‖vec.2‖]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg vec.1]

theorem angular_le_length (vec : Point size) : ‖vec.2‖ ≤ length vec := by
  have := length_sq vec
  rw [dot_self] at this
  nlinarith [length_nonneg vec, sq_nonneg vec.1, norm_nonneg vec.2]

def IsCylTangent (point vec : Point size) : Prop := inner ℝ point.2 vec.2 = 0

theorem IsCylTangent.add {point first second : Point size} (hf : IsCylTangent point first)
    (hs : IsCylTangent point second) : IsCylTangent point (first + second) := by
  simp [IsCylTangent, inner_add_right, show inner ℝ point.2 first.2 = 0 from hf,
    show inner ℝ point.2 second.2 = 0 from hs]

theorem IsCylTangent.sub {point first second : Point size} (hf : IsCylTangent point first)
    (hs : IsCylTangent point second) : IsCylTangent point (first - second) := by
  simp [IsCylTangent, inner_sub_right, hf, hs, show inner ℝ point.2 first.2 = 0 from hf,
    show inner ℝ point.2 second.2 = 0 from hs]

theorem IsCylTangent.smul {point vec : Point size} (hv : IsCylTangent point vec) (scalar : ℝ) :
    IsCylTangent point (scalar • vec) := by simp [IsCylTangent, real_inner_smul_right, show inner ℝ point.2 vec.2 = 0 from hv]

theorem tangent_timeAxis (point : Point size) : IsCylTangent point timeAxis := by simp [IsCylTangent, timeAxis]

theorem tangent_mem {point : Point size} (unit : ‖point.2‖ = 1) (vec : Point size) : IsCylTangent point (tangent point vec) := by
  simp [IsCylTangent, tangent, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, unit]

theorem tangent_fixed {point vec : Point size} (hv : IsCylTangent point vec) : tangent point vec = vec := by
  simp [tangent, show inner ℝ point.2 vec.2 = 0 from hv]

theorem grad_mem {point : Point size} (unit : ‖point.2‖ = 1) (field : Point size → ℝ) :
    IsCylTangent point (grad field point) := tangent_mem unit _

theorem normal_mem {point : Point size} (unit : ‖point.2‖ = 1) (field : Point size → ℝ) :
    IsCylTangent point (unitNormal field point) := (grad_mem unit field).smul _

theorem pairing_tangent {point vec normal : Point size} (hn : IsCylTangent point normal) :
    pairing (tangent point vec) normal = pairing vec normal := by
  simp [pairing, tangent, inner_sub_left, real_inner_smul_left, show inner ℝ point.2 normal.2 = 0 from hn]

theorem dot_grad {field : Point size → ℝ} {point vec : Point size} (hd : DifferentiableAt ℝ field point)
    (hv : IsCylTangent point vec) : pairing (grad field point) vec = fderiv ℝ field point vec := by
  rw [grad, pairing_tangent hv]
  have sl := hd.hasFDerivAt.comp point.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) point.1 point.2)
  simp only [pairing, inner_gradient_left]
  rw [show fderiv ℝ (fun pos => field (point.1, pos)) point.2 = _ from sl.fderiv]
  have split : vec = vec.1 • ((1, 0) : Point size) + (0, vec.2) := by ext <;> simp
  conv_rhs => rw [split, map_add, map_smul]
  simp [mul_comm]

theorem normal_length_one {field : Point size → ℝ} {point : Point size} (hn : 0 < length (grad field point)) :
    pairing (unitNormal field point) (unitNormal field point) = 1 := by
  simp only [unitNormal, dot_smul_left, dot_smul_right, ← length_sq (grad field point)]
  field_simp

theorem grad_eq_length_normal {field : Point size → ℝ} {point : Point size} (hn : 0 < length (grad field point)) :
    grad field point = length (grad field point) • unitNormal field point := by simp [unitNormal, smul_smul, hn.ne']

theorem pairing_pos_regular {graph : LevelGraph size} {point : Point size} (hp : graph.positivePairing point) :
    0 < length (grad graph.defining point) := by
  by_contra! hn
  have hz := le_antisymm hn (length_nonneg _)
  simpa [LevelGraph.positivePairing, unitNormal, hz, pairing] using hp

theorem angular_unit_length {graph : LevelGraph size} {point : Point size} (hp : point ∈ graph.carrier) :
    1 ≤ length (grad graph.distance point) := (graph.angular_unit point hp.1 hp.2.1) ▸ angular_le_length _

def cylTangentMap (point : Point size) : Point size →L[ℝ] Point size :=
  (ContinuousLinearMap.fst ℝ ℝ (Vector size)).prod
    (ContinuousLinearMap.snd ℝ ℝ (Vector size) -
      (((innerSL ℝ point.2).comp (ContinuousLinearMap.snd ℝ ℝ (Vector size))).smulRight point.2))

theorem cylTangentMap_apply (point vec : Point size) : cylTangentMap point vec = tangent point vec := rfl

def dotLinear (first : Point size) : Point size →L[ℝ] ℝ :=
  first.1 • ContinuousLinearMap.fst ℝ ℝ (Vector size) +
    (innerSL ℝ first.2).comp (ContinuousLinearMap.snd ℝ ℝ (Vector size))

theorem dotLinear_apply (first second : Point size) : dotLinear first second = pairing first second := rfl

end Cartan.AngularCylinder
