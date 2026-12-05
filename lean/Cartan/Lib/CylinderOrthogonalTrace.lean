import Cartan.Lib.CylinderProjectedVectors

noncomputable section

open Real Finset

namespace Cartan.AngularCylinder

variable {size : ℕ}

def cutNormal (normal vec : Point size) : Point size := vec - pairing vec normal • normal

theorem cut_dot {normal vec : Point size} (hu : pairing normal normal = 1) :
    pairing (cutNormal normal vec) normal = 0 := by simp [cutNormal, hu]

theorem cut_square {normal vec : Point size} (hu : pairing normal normal = 1) :
    length (cutNormal normal vec) ^ 2 = length vec ^ 2 - pairing vec normal ^ 2 := by
  simp only [length_sq, cutNormal, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hu,
    dot_comm normal vec]; ring

theorem cut_le {normal vec : Point size} (hu : pairing normal normal = 1) : length (cutNormal normal vec) ≤ length vec := by
  nlinarith [cut_square (vec := vec) hu, sq_nonneg (pairing vec normal), length_nonneg vec, length_nonneg (cutNormal normal vec)]

theorem abs_dot_unit {normal vec : Point size} (hu : pairing normal normal = 1) : |pairing vec normal| ≤ length vec := by
  apply (sq_le_sq₀ (abs_nonneg _) (length_nonneg _)).mp
  rw [sq_abs]
  nlinarith [cut_square (vec := vec) hu, sq_nonneg (length (cutNormal normal vec))]

def cylinderBasis : Option (Fin size) → Point size
  | none => timeAxis
  | some index => (0, EuclideanSpace.single index 1)

private theorem basis_expansion (vec : Point size) : ∑ index, pairing (cylinderBasis index) vec • cylinderBasis index = vec := by
  classical
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [cylinderBasis, timeAxis, pairing, Prod.fst_sum]
  · ext coord
    simp [cylinderBasis, timeAxis, pairing, EuclideanSpace.inner_single_left, Prod.snd_sum,
      Pi.single_apply, mul_ite]

def cylinderFrame (point : Point size) (index : Option (Fin size)) := tangent point (cylinderBasis index)

theorem frame_expansion {point normal : Point size} (hn : IsCylTangent point normal) :
    ∑ index, pairing (cylinderFrame point index) normal • cylinderFrame point index = normal := by
  have expan := congrArg (cylTangentMap point) (basis_expansion normal)
  simpa only [map_sum, map_smul, cylTangentMap_apply, tangent_fixed hn, cylinderFrame, pairing_tangent hn] using expan

def hessianForm (field : Point size → ℝ) (point : Point size) : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (hessian field point)
    (fun first second vec => by
      unfold hessian
      simp only [← cylTangentMap_apply, map_add, dot_add_left])
    (fun scalar first vec => by
      unfold hessian
      simp only [← cylTangentMap_apply, map_smul, dot_smul_left, smul_eq_mul])
    (fun first second vec => by
      unfold hessian
      simp only [← cylTangentMap_apply, map_add, dot_add_right])
    (fun scalar first vec => by
      unfold hessian
      simp only [← cylTangentMap_apply, map_smul, dot_smul_right, smul_eq_mul])

def timeForm : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun first second : Point size => first.1 * second.1)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp [mul_left_comm])

def tangentTrace (point normal : Point size) (form : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ) :=
  ∑ index, form (cutNormal normal (cylinderFrame point index)) (cutNormal normal (cylinderFrame point index))

theorem tangentTrace_eq {point normal : Point size} (hn : IsCylTangent point normal) (hu : pairing normal normal = 1)
    (form : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ) :
    tangentTrace point normal form = (∑ index, form (cylinderFrame point index) (cylinderFrame point index)) - form normal normal := by
  let frame := cylinderFrame point
  let coeff := fun index => pairing (frame index) normal
  have expan : ∑ index, coeff index • frame index = normal := frame_expansion hn
  have left := congrArg (fun vec => form vec normal) expan
  have right := congrArg (form normal) expan
  have norm := congrArg (dotLinear normal) expan
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at left right norm
  simp only [dotLinear_apply, hu, dot_comm normal] at norm
  change ∑ index, coeff index * coeff index = 1 at norm
  change (∑ index, form (cutNormal normal (frame index)) (cutNormal normal (frame index))) = _
  simp only [cutNormal, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  change (∑ index, (form (frame index) (frame index) - coeff index * form normal (frame index) -
    coeff index * (form (frame index) normal - coeff index * form normal normal))) = _
  simp_rw [mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, left, right, norm]
  dsimp [frame]; ring

theorem time_tangentTrace {point normal : Point size} (hn : IsCylTangent point normal) (hu : pairing normal normal = 1) :
    tangentTrace point normal timeForm = 1 - normal.1 ^ 2 := by
  rw [tangentTrace_eq hn hu, Fintype.sum_option]
  simp [timeForm, cylinderFrame, cylinderBasis, tangent, timeAxis, pow_two]

theorem weightedMean_trace (drift : ℝ → ℝ) (field : Point size → ℝ) (point : Point size) :
    weightedMean drift field point = -tangentTrace point (unitNormal field point) (hessianForm field point) /
      length (grad field point) - drift point.1 * (unitNormal field point).1 := by
  simp only [weightedMean, zero_sub, tangentTrace, Fintype.sum_option, neg_div]
  rfl

theorem hessian_normal_difference {point normal parallel : Point size} {form : Point size →ₗ[ℝ] Point size →ₗ[ℝ] ℝ}
    {bound : ℝ} (hn : pairing normal normal = 1) (hm : pairing parallel parallel = 1)
    (estimate : ∀ left right, |form left right| ≤ bound * length left * length right) :
    |form parallel parallel - form normal normal| ≤ 2 * bound * length (cutNormal normal parallel) := by
  have hd : length (parallel - normal) ^ 2 = 2 - 2 * pairing parallel normal := by
    simp [length_sq, dot_comm normal parallel, hn, hm]; ring
  have hs : length (parallel + normal) ^ 2 = 2 + 2 * pairing parallel normal := by
    simp [length_sq, dot_comm normal parallel, hn, hm]; ring
  have hc := cut_square (vec := parallel) hn
  rw [length_sq parallel, hm] at hc
  have prod : length (parallel - normal) * length (parallel + normal) = 2 * length (cutNormal normal parallel) := by
    apply (sq_eq_sq₀ (mul_nonneg (length_nonneg _) (length_nonneg _)) (by have := length_nonneg (cutNormal normal parallel); positivity)).mp
    rw [mul_pow, hd, hs, mul_pow, hc]; ring
  have pol : 2 * (form parallel parallel - form normal normal) =
      form (parallel - normal) (parallel + normal) + form (parallel + normal) (parallel - normal) := by simp; ring
  have lhs := abs_add_le (form (parallel - normal) (parallel + normal)) (form (parallel + normal) (parallel - normal))
  rw [← pol, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at lhs
  have both := lhs.trans (add_le_add (estimate (parallel - normal) (parallel + normal)) (estimate (parallel + normal) (parallel - normal)))
  nlinarith [congrArg (fun value => bound * value) prod]

end Cartan.AngularCylinder
