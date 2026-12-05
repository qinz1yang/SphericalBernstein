import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedMeridianParallelFrame

open FoldedSquareTube

abbrev normalOf (curve : ℝ → Vec 3) (label : ℝ) :=
  direction (crossVec (curve label) (deriv curve label))

private theorem euclidean_dot (first second : Vec 3) :
    ⟪first, second⟫_ℝ = first.ofLp ⬝ᵥ second.ofLp := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem area_square (first second : Vec 3) :
    ‖crossVec first second‖ ^ 2 = ‖first‖ ^ 2 * ‖second‖ ^ 2 - ⟪first, second⟫_ℝ ^ 2 := by
  calc
    _ = ⟪crossVec first second, crossVec first second⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪first, first⟫_ℝ * ⟪second, second⟫_ℝ - ⟪first, second⟫_ℝ * ⟪second, first⟫_ℝ := by
      simp only [euclidean_dot, crossVec, cross_dot_cross]
    _ = _ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm second first]; ring

private theorem normal_perps (curve : ℝ → Vec 3) (label : ℝ) :
    ⟪normalOf curve label, curve label⟫_ℝ = 0 ∧ ⟪normalOf curve label, deriv curve label⟫_ℝ = 0 := by
  constructor <;> rw [real_inner_comm] <;>
    simp [normalOf, direction, real_inner_smul_right, euclidean_dot, crossVec, dot_cross_self, dot_self_cross]

private theorem inner_rate_of_constant {first second : ℝ → Vec 3} {label value : ℝ}
    (member : label ∈ labels) (left : DifferentiableAt ℝ first label) (right : DifferentiableAt ℝ second label)
    (fixed : ∀ arg ∈ labels, ⟪first arg, second arg⟫_ℝ = value) :
    ⟪first label, deriv second label⟫_ℝ + ⟪deriv first label, second label⟫_ℝ = 0 := by
  have unique := uniqueDiffOn_Icc (show -(Real.pi/6) < Real.pi/6 by linarith [Real.pi_pos]) label member
  have rate := (left.hasDerivAt.inner ℝ right.hasDerivAt).hasDerivWithinAt.derivWithin unique
  have eqn := derivWithin_congr (f := fun _ : ℝ => value) (f₁ := fun arg => ⟪first arg, second arg⟫_ℝ)
    fixed (fixed label member)
  rw [eqn] at rate
  simpa using rate.symm

private theorem cross_ne_zero {curve : ℝ → Vec 3} (chart : FoldedMeridian.SignedSection curve)
    {label : ℝ} (mem : label ∈ labels) (immersed : deriv curve label ≠ 0) :
    crossVec (curve label) (deriv curve label) ≠ 0 := by
  have diff := (chart.contDiffAt label mem).differentiableAt (by norm_num)
  have orth := inner_rate_of_constant (value := 1) mem diff diff
    (fun arg ha => by rw [real_inner_self_eq_norm_sq, chart.norm_eq_one arg ha, one_pow])
  rw [real_inner_comm (curve label) (deriv curve label)] at orth
  have square := area_square (curve label) (deriv curve label)
  rw [chart.norm_eq_one label mem, show ⟪curve label, deriv curve label⟫_ℝ = 0 by linarith only [orth]] at square
  intro vanish
  rw [vanish, norm_zero] at square
  nlinarith only [square, sq_pos_of_pos (norm_pos_iff.mpr immersed)]

theorem unit_normal_frame {curve : ℝ → Vec 3} (chart : FoldedMeridian.SignedSection curve)
    {label : ℝ} (mem : label ∈ labels) (immersed : deriv curve label ≠ 0) :
    ‖normalOf curve label‖ = 1 ∧ ⟪normalOf curve label, curve label⟫_ℝ = 0 :=
  ⟨NormedSpace.norm_normalize_eq_one_iff.mpr (cross_ne_zero chart mem immersed), (normal_perps curve label).1⟩

theorem normal_differentiable {curve : ℝ → Vec 3} (chart : FoldedMeridian.SignedSection curve)
    {label : ℝ} (mem : label ∈ labels) (immersed : deriv curve label ≠ 0) :
    DifferentiableAt ℝ (normalOf curve) label := by
  have smooth := chart.contDiffAt label mem
  have left := (differentiableAt_piLp 2).mp (smooth.differentiableAt (by norm_num))
  have right := (differentiableAt_piLp 2).mp
    ((smooth.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
  let raw := fun arg => crossVec (curve arg) (deriv curve arg)
  have diff : DifferentiableAt ℝ raw label := by
    apply (differentiableAt_piLp 2).mpr
    intro index
    fin_cases index <;> apply DifferentiableAt.sub <;> exact (left _).mul (right _)
  have nonzero : raw label ≠ 0 := cross_ne_zero chart mem immersed
  exact ((diff.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul diff

private theorem frame_ext_zero (point velocity test : Vec 3) (nonzero : crossVec point velocity ≠ 0)
    (radial : ⟪point, test⟫_ℝ = 0) (tangent : ⟪velocity, test⟫_ℝ = 0)
    (normal : ⟪direction (crossVec point velocity), test⟫_ℝ = 0) : test = 0 := by
  have triple : crossVec (crossVec point velocity) test = ⟪point, test⟫_ℝ • velocity - ⟪velocity, test⟫_ℝ • point := by
    ext index
    fin_cases index <;> simp [crossVec, cross_apply, euclidean_dot, dotProduct, Fin.sum_univ_three] <;> ring
  rw [radial, tangent, zero_smul, zero_smul, sub_self] at triple
  have area := area_square (crossVec point velocity) test
  have ortho : ⟪crossVec point velocity, test⟫_ℝ = 0 := by
    simpa [direction, real_inner_smul_left, norm_ne_zero_iff.mpr nonzero] using normal
  rw [triple, norm_zero, ortho] at area
  by_contra h
  nlinarith only [area, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr nonzero)) (sq_pos_of_pos (norm_pos_iff.mpr h))]

theorem normal_rate {curve : ℝ → Vec 3} (chart : FoldedMeridian.SignedSection curve)
    (immersed : ∀ arg ∈ labels, deriv curve arg ≠ 0) {label : ℝ} (mem : label ∈ labels) :
    deriv (normalOf curve) label =
      -(⟪deriv (deriv curve) label, normalOf curve label⟫_ℝ / ‖deriv curve label‖ ^ 2) • deriv curve label := by
  let normal := normalOf curve
  let velocity := deriv curve
  let curvature := ⟪deriv velocity label, normal label⟫_ℝ / ‖velocity label‖ ^ 2
  have smooth := chart.contDiffAt label mem
  have positionDiff := smooth.differentiableAt (by norm_num)
  have velocityDiff : DifferentiableAt ℝ velocity label :=
    (smooth.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have normalDiff : DifferentiableAt ℝ normal label := normal_differentiable chart mem (immersed label mem)
  have posOrth := inner_rate_of_constant (value := 1) mem positionDiff positionDiff (fun arg ha => by
    rw [real_inner_self_eq_norm_sq, chart.norm_eq_one arg ha, one_pow])
  have unitOrth := inner_rate_of_constant (value := 1) mem normalDiff normalDiff (fun arg ha => by
    rw [real_inner_self_eq_norm_sq, (unit_normal_frame chart ha (immersed arg ha)).1, one_pow])
  have radial := inner_rate_of_constant mem positionDiff normalDiff (fun arg _ =>
    (real_inner_comm _ _).trans (normal_perps curve arg).1)
  have tangent := inner_rate_of_constant mem velocityDiff normalDiff (fun arg _ =>
    (real_inner_comm _ _).trans (normal_perps curve arg).2)
  have crossOrth : ⟪velocity label, normal label⟫_ℝ = 0 := (real_inner_comm _ _).trans (normal_perps curve label).2
  change ⟪curve label, deriv normal label⟫_ℝ + ⟪velocity label, normal label⟫_ℝ = 0 at radial
  rw [crossOrth, add_zero] at radial
  rw [real_inner_comm (normal label) (deriv normal label)] at unitOrth
  change ⟪curve label, velocity label⟫_ℝ + ⟪velocity label, curve label⟫_ℝ = 0 at posOrth
  rw [real_inner_comm (curve label) (velocity label)] at posOrth
  have zero : deriv normal label + curvature • velocity label = 0 := by
    apply frame_ext_zero (curve label) (velocity label) _ (cross_ne_zero chart mem (immersed label mem))
    · rw [inner_add_right, real_inner_smul_right, radial, show ⟪curve label, velocity label⟫_ℝ = 0 by linarith only [posOrth]]; ring
    · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [curvature]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (immersed label mem)))]
      exact tangent
    · change ⟪normal label, deriv normal label + curvature • velocity label⟫_ℝ = 0
      rw [inner_add_right, real_inner_smul_right, (normal_perps curve label).2, mul_zero, add_zero]
      linarith only [unitOrth]
  change deriv normal label = (-curvature) • velocity label
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left zero

end Cartan.FoldedMeridianParallelFrame
