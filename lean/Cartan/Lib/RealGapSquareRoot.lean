import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

noncomputable section

open scoped NNReal

namespace Cartan.Spectral

variable {Energy : Type*} [NormedAddCommGroup Energy] [InnerProductSpace ℝ Energy]
  [CompleteSpace Energy]

local notation "Op" => Energy →L[ℝ] Energy

theorem norm_one_sub_square_of_lower_bound (operator : Op) (adjoint : IsSelfAdjoint operator)
    {lower : ℝ} (nonneg : 0 ≤ lower) (at_most_one : lower ≤ 1)
    (contractive : ‖operator‖ ≤ 1) (bounded_below : ∀ vector, lower * ‖vector‖ ≤ ‖operator vector‖) :
    ‖1 - operator ^ 2‖ ≤ 1 - lower ^ 2 := by
  have symm : IsSelfAdjoint (1 - operator ^ 2) := (IsSelfAdjoint.one _).sub (adjoint.pow 2)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ symm.isSymmetric]
  apply ciSup_le
  intro vector
  by_cases zero : vector = 0
  · simp only [zero, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    nlinarith
  have denom : 0 < ‖vector‖ ^ 2 := by positivity
  have top : ‖operator vector‖ ≤ ‖vector‖ := (operator.le_opNorm vector).trans <| by
    simpa using mul_le_mul_of_nonneg_right contractive (norm_nonneg vector)
  have upper_sq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr top
  have lower_sq := (sq_le_sq₀ (mul_nonneg nonneg (norm_nonneg _)) (norm_nonneg _)).mpr
    (bounded_below vector)
  have form : inner ℝ ((1 - operator ^ 2 : Op) vector) vector =
      ‖vector‖ ^ 2 - ‖operator vector‖ ^ 2 := by
    change inner ℝ (vector - operator (operator vector)) vector = _
    rw [inner_sub_left, adjoint.isSymmetric.apply_clm (operator vector) vector]
    simp only [real_inner_self_eq_norm_sq]
  change |inner ℝ ((1 - operator ^ 2 : Op) vector) vector / ‖vector‖ ^ 2| ≤ _
  rw [form, abs_of_nonneg (div_nonneg (sub_nonneg.mpr upper_sq) denom.le), div_le_iff₀ denom]
  nlinarith only [lower_sq]

theorem exists_commuting_square_root_near_one (operator : Op) (adjoint : IsSelfAdjoint operator)
    {radius : ℝ} (nonneg : 0 ≤ radius) (small : radius < 1)
    (close : ‖1 - operator ^ 2‖ ≤ 2 * radius - radius ^ 2) :
    ∃ root : Op, IsSelfAdjoint root ∧ Commute operator root ∧ root * root = operator ^ 2 ∧
      ‖1 - root‖ ≤ radius := by
  let domain : Set Op := {value | ‖value‖ ≤ radius} ∩
    ({value | star value = value} ∩ {value | operator * value = value * operator})
  have closed : IsClosed domain := (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_eq continuous_star continuous_id).inter
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)))
  let step : Op → Op := fun value => (1 / 2 : ℝ) • ((1 - operator ^ 2) + value ^ 2)
  have maps : Set.MapsTo step domain domain := by
    intro value member
    obtain ⟨size, symm, comm⟩ := member
    have hs : IsSelfAdjoint value := symm
    have hc : Commute operator value := comm
    refine ⟨?_, ?_, ?_⟩
    · change ‖(1 / 2 : ℝ) • ((1 - operator ^ 2) + value ^ 2)‖ ≤ radius
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
      have sq_norm : ‖value ^ 2‖ ≤ ‖value‖ ^ 2 := by simpa only [pow_two] using norm_mul_le value value
      have bound := (norm_add_le (1 - operator ^ 2) (value ^ 2)).trans
        (add_le_add close (sq_norm.trans ((sq_le_sq₀ (norm_nonneg _) nonneg).mpr size)))
      linarith
    · exact (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (((IsSelfAdjoint.one _).sub
        (adjoint.pow 2)).add (hs.pow 2))
    · exact (((Commute.one_right operator).sub_right ((Commute.refl operator).pow_right 2)).add_right
        (hc.pow_right 2)).smul_right (1 / 2 : ℝ)
  let constant : ℝ≥0 := ⟨radius, nonneg⟩
  have contraction : ContractingWith constant (maps.restrict step domain domain) := by
    refine ⟨small, LipschitzWith.of_dist_le_mul fun left right => ?_⟩
    change dist (step left.val) (step right.val) ≤ radius * dist left.val right.val
    simp only [dist_eq_norm, step, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1 / 2 : ℝ))]
    have product_eq : left.val ^ 2 - right.val ^ 2 =
        left.val * (left.val - right.val) + (left.val - right.val) * right.val := by noncomm_ring
    rw [product_eq]
    have bound := (norm_add_le (left.val * (left.val - right.val))
      ((left.val - right.val) * right.val)).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right left.property.1 (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left right.property.1 (norm_nonneg _))))
    linarith
  have zero_mem : (0 : Op) ∈ domain := ⟨by simpa using nonneg, by simp, by simp⟩
  obtain ⟨value, mem, fixed, _⟩ := contraction.exists_fixedPoint' closed.isComplete maps
    zero_mem (edist_ne_top _ _)
  have twice := congrArg ((2 : ℝ) • ·) fixed.eq
  change (2 : ℝ) • ((1 / 2 : ℝ) • ((1 - operator ^ 2) + value ^ 2)) = 2 • value at twice
  norm_num [smul_smul, two_smul] at twice
  refine ⟨1 - value, (IsSelfAdjoint.one _).sub mem.2.1, (Commute.one_right _).sub_right mem.2.2,
    ?_, by simpa using mem.1⟩
  calc
    (1 - value) * (1 - value) = 1 + value ^ 2 - (value + value) := by noncomm_ring
    _ = operator ^ 2 := by rw [← twice]; abel

end Cartan.Spectral
