import Cartan.Lib.AngularCylinderAdaptedTrace
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.AngularSlopeBochner

noncomputable section

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ} {point : Point size}

abbrev IsTangent (point vec : Point size) := inner ℝ point.2 vec.2 = 0

theorem cylPair_comm (left right : Point size) : pairing left right = pairing right left := by
  simp only [pairing, real_inner_comm left.2 right.2, mul_comm left.1 right.1]

theorem cylPair_sub_left (left right vec : Point size) :
    pairing (left - right) vec = pairing left vec - pairing right vec := by
  change pairingForm (left - right) vec = _
  rw [map_sub]; rfl

theorem cylPair_sub_right (vec left right : Point size) :
    pairing vec (left - right) = pairing vec left - pairing vec right :=
  (pairingForm vec).map_sub ..

theorem cylPair_smul_left (scale : ℝ) (left right : Point size) :
    pairing (scale • left) right = scale * pairing left right := by
  change pairingForm (scale • left) right = _
  rw [map_smul]; rfl

theorem cylPair_smul_right (scale : ℝ) (left right : Point size) :
    pairing left (scale • right) = scale * pairing left right := (pairingForm left).map_smul ..

theorem length_nonneg (vec : Point size) : 0 ≤ length vec := Real.sqrt_nonneg _

theorem length_sq (vec : Point size) : length vec ^ 2 = pairing vec vec := by
  apply Real.sq_sqrt
  unfold pairing
  exact add_nonneg (mul_self_nonneg _) real_inner_self_nonneg

theorem pair_lp (left right : Point size) :
    pairing left right = inner ℝ (WithLp.toLp 2 left) (WithLp.toLp 2 right) := by
  simp [pairing, mul_comm]

theorem length_lp (vec : Point size) : length vec = ‖WithLp.toLp 2 vec‖ := by
  simp [length, pair_lp, real_inner_self_eq_norm_sq]

theorem pair_abs_le (left right : Point size) :
    |pairing left right| ≤ length left * length right := by
  rw [pair_lp, length_lp, length_lp]
  exact abs_real_inner_le_norm ..

theorem length_sub_rev (left right : Point size) : length (left - right) = length (right - left) := by
  simp only [length_lp, WithLp.toLp_sub, norm_sub_rev (WithLp.toLp 2 left)]

theorem tangent_mem (hx : inner ℝ point.2 point.2 = 1) (vec : Point size) :
    IsTangent point (tangent point vec) := by
  simp only [IsTangent, tangent, inner_sub_right, real_inner_smul_right, hx, mul_one, sub_self]

theorem tangent_fixed {vec : Point size} (hv : IsTangent point vec) : tangent point vec = vec :=
  tangentLinear_fixed point vec hv

theorem sub_mem {left right : Point size} (hl : IsTangent point left) (hr : IsTangent point right) :
    IsTangent point (left - right) := by
  simpa only [IsTangent, Prod.snd_sub, inner_sub_right, hl, hr, sub_zero]

theorem smul_mem {vec : Point size} (hv : IsTangent point vec) (scale : ℝ) :
    IsTangent point (scale • vec) := by
  simp only [IsTangent, Prod.smul_snd, real_inner_smul_right, hv, mul_zero]

theorem pair_tangent_left {vec : Point size} (hv : IsTangent point vec) (other : Point size) :
    pairing (tangent point other) vec = pairing other vec := by
  simp [pairing, tangent, inner_sub_left, real_inner_smul_left, hv]

theorem pair_tangent_right {vec : Point size} (hv : IsTangent point vec) (other : Point size) :
    pairing vec (tangent point other) = pairing vec other := by
  rw [cylPair_comm, pair_tangent_left hv, cylPair_comm]

theorem grad_mem (hx : inner ℝ point.2 point.2 = 1) (field : Point size → ℝ) :
    IsTangent point (grad field point) := tangent_mem hx _

theorem normal_mem (hx : inner ℝ point.2 point.2 = 1) (field : Point size → ℝ) :
    IsTangent point (unitNormal field point) := smul_mem (grad_mem hx _) _

theorem normalized_self {vec : Point size} (hv : length vec ≠ 0) :
    pairing ((length vec)⁻¹ • vec) ((length vec)⁻¹ • vec) = 1 := by
  rw [cylPair_smul_left, cylPair_smul_right, ← length_sq]
  field_simp

theorem normal_length {field : Point size → ℝ} (hf : length (grad field point) ≠ 0) :
    length (unitNormal field point) = 1 := by
  rw [length, unitNormal, normalized_self hf, Real.sqrt_one]

theorem grad_eq_length_normal {field : Point size → ℝ} (hf : length (grad field point) ≠ 0) :
    grad field point = length (grad field point) • unitNormal field point := by
  simp [unitNormal, smul_smul, hf]

theorem defining_length_ne {graph : LevelGraph size} (hp : graph.positivePairing point) :
    length (grad graph.defining point) ≠ 0 := by
  intro hz
  simpa [LevelGraph.positivePairing, unitNormal, hz, pairing] using hp

theorem distance_length_ge {graph : LevelGraph size} (hp : point ∈ graph.carrier) :
    1 ≤ length (grad graph.distance point) := by
  have hu := graph.angular_unit point hp.1 hp.2.1
  have hsq := length_sq (grad graph.distance point)
  simp only [pairing, real_inner_self_eq_norm_sq, hu, one_pow] at hsq
  nlinarith [length_nonneg (grad graph.distance point), sq_nonneg (grad graph.distance point).1]

theorem surface_grad_eq {graph : LevelGraph size} (hx : inner ℝ point.2 point.2 = 1)
    (field : Point size → ℝ) : graph.surfaceGrad field point = grad field point -
      pairing (grad field point) (unitNormal graph.defining point) • unitNormal graph.defining point := by
  simp only [LevelGraph.surfaceGrad, levelProjection, tangent_fixed (grad_mem hx field)]

theorem surface_grad_mem {graph : LevelGraph size} (hx : inner ℝ point.2 point.2 = 1)
    (field : Point size → ℝ) : IsTangent point (graph.surfaceGrad field point) := by
  rw [surface_grad_eq hx]; exact sub_mem (grad_mem hx _) (smul_mem (normal_mem hx _) _)

theorem pair_residual {vec normal : Point size} (hn : pairing normal normal = 1) :
    pairing vec (vec - pairing vec normal • normal) = length (vec - pairing vec normal • normal) ^ 2 := by
  rw [length_sq, cylPair_sub_left, cylPair_smul_left, cylPair_sub_right normal, cylPair_smul_right, hn,
    cylPair_comm normal vec]; ring

theorem normalized_close {vec normal : Point size} (hq : 1 ≤ length vec)
    (hn : pairing normal normal = 1) (hw : 0 ≤ pairing vec normal) :
    length ((length vec)⁻¹ • vec - normal) ≤ 2 * length (vec - pairing vec normal • normal) := by
  let mag := length vec
  let weight := pairing vec normal
  let diff := (length vec)⁻¹ • vec - normal
  let residual := vec - pairing vec normal • normal
  have hne : mag ≠ 0 := by dsimp [mag]; linarith
  have hres : length residual ^ 2 = mag ^ 2 - weight ^ 2 := by
    simp only [residual, mag, weight, length_sq, cylPair_sub_left, cylPair_sub_right,
      cylPair_smul_left, cylPair_smul_right, hn, cylPair_comm normal vec]; ring
  have hdiff : mag * length diff ^ 2 = 2 * (mag - weight) := by
    dsimp only [diff, mag, weight]
    rw [length_sq, cylPair_sub_left, cylPair_sub_right, cylPair_sub_right, normalized_self hne,
      cylPair_comm normal, cylPair_smul_left, hn]
    change mag * (1 - mag⁻¹ * weight - (mag⁻¹ * weight - 1)) = 2 * (mag - weight)
    field_simp; ring
  have hbound : length diff ^ 2 ≤ 2 * length residual ^ 2 := calc
    _ ≤ mag * length diff ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hq
    _ ≤ (mag + weight) * (mag * length diff ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg (length_nonneg _) (sq_nonneg _)) (by dsimp [mag, weight]; linarith)
    _ = _ := by rw [hdiff, hres]; ring
  change length diff ≤ 2 * length residual
  nlinarith [sq_nonneg (length residual), length_nonneg residual, length_nonneg diff]

end Cartan.AngularCylinder.Contact
