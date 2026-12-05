import Cartan.Lib.BindingSolutionScalarExtension
import Cartan.Lib.CylinderLiftCoordinates
import Cartan.Lib.AngularContactMetric

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.BindingLevelPhysicalVelocity

open AngularCylinder Round Cylinder BindingSolutionNormalSecants

theorem join_sq {dim : ℕ} (front : Vec dim) (angle : Vec 6) :
    ‖join front angle‖ ^ 2 = ‖front‖ ^ 2 + ‖angle‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using join_inner front front angle angle

theorem pole_join {dim : ℕ} (axis : Vec dim) : pole axis = join axis (0 : Vec 6) := by
  apply (coordinates dim).injective
  rw [pole_blocks]
  change WithLp.toLp 2 (axis, (0 : WithLp 2 (traceFree × ℝ))) =
    WithLp.toLp 2 (((split dim 6) (join axis (0 : Vec 6))).fst, _)
  simp [Polar.split_join_blocks]; rfl

theorem pole_chord {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) {angle : Vec 6}
    (angleUnit : ‖angle‖ = 1) {time : ℝ} (nonneg : 0 ≤ time) :
    dist (location time angle axis) (pole axis) ≤ 2 * warp time := by
  rw [dist_eq_norm,pole_join,location,← joinCLM_apply,← joinCLM_apply,← map_sub]
  change ‖joinCLM dim 6 (Real.tanh time • axis - axis,warp time • angle - 0)‖ ≤ _
  rw [joinCLM_apply,sub_zero,← one_smul ℝ axis, smul_smul,mul_one,← sub_smul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*warp time)).mp
  rw [join_sq,norm_smul,norm_smul,unit,angleUnit,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have partition := warp_sq_add_tanh_sq time
  have tanNonneg : 0 ≤ Real.tanh time := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr nonneg) (Real.cosh_pos _).le
  have tanLe : Real.tanh time ≤ 1 := by nlinarith [sq_nonneg (warp time)]
  nlinarith [mul_nonneg tanNonneg (sub_nonneg.mpr tanLe),sq_nonneg (warp time)]

theorem first_le_length (vel : Point 6) : |vel.1| ≤ length vel := by
  apply (sq_le_sq₀ (abs_nonneg _) (Contact.len_nonneg _)).mp
  rw [sq_abs,Contact.len_sq,Contact.pair_self]
  linarith [sq_nonneg ‖vel.2‖]

theorem scalar_join {dim : ℕ} (front : Vec dim) (back : Vec 6) : scalar dim (join front back) = back (Fin.last 5) := by
  rw [scalar_blocks]; change lastCoord ((split 5 1) ((split dim 6) (join front back)).snd).snd = _
  rw [Polar.split_join_blocks]; rfl

theorem curve_vertical {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) {point vel : Point 6}
    (unitPoint : ‖point.2‖ = 1) (away : point.1 ≠ 0) (tangent : ⟪point.2,vel.2⟫_ℝ = 0)
    {curve : ℝ → Point 6} (base : curve 0 = point) (der : HasDerivAt curve vel 0) {eps : ℝ}
    (small : ∀ (path : ℝ → Vec (dim+6)) (speed : Vec (dim+6)),
      path = (fun step => location |(curve step).1| (curve step).2 axis) → HasDerivAt path speed 0 →
      |scalar dim speed| ≤ eps * ‖speed‖) :
    |vel.2 (Fin.last 5)| ≤ (eps + |point.2 (Fin.last 5)|) * length vel := by
  let time := |point.1|
  let radial := warp time
  let axial := Real.tanh time
  obtain ⟨rate,rateEq,timeDer⟩ : ∃ rate : ℝ, |rate| = |vel.1| ∧ HasDerivAt (fun step => |(curve step).1|) rate 0 := by
    have first : HasDerivAt (fun step => (curve step).1) vel.1 0 := (ContinuousLinearMap.fst ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt 0 der
    rcases away.lt_or_gt with neg | pos
    · refine ⟨-vel.1,abs_neg _,?_⟩
      have dn := hasDerivAt_abs_neg (by simpa only [base] using neg : (curve 0).1 < 0)
      simpa only [neg_one_mul,Function.comp_def] using dn.comp 0 first
    · refine ⟨vel.1,rfl,?_⟩
      have dp := hasDerivAt_abs_pos (by simpa only [base] using pos : 0 < (curve 0).1)
      simpa only [one_mul,Function.comp_def] using dp.comp 0 first
  let radialRate := -(radial*axial)*rate
  let speed := join ((radial^2 * rate) • axis) (radial • vel.2 + radialRate • point.2)
  have timeBase : |(curve 0).1| = time := by rw [base]
  have rd := (hasDerivAt_warp |(curve 0).1|).comp 0 timeDer
  have ad := (hasDerivAt_tanh_warp |(curve 0).1|).comp 0 timeDer
  have angular : HasDerivAt (fun step => (curve step).2) vel.2 0 := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt 0 der
  have whole := (joinCLM dim 6).hasFDerivAt.comp_hasDerivAt 0 ((ad.smul_const axis).prodMk (rd.smul angular))
  have speedDer : HasDerivAt (fun step => location |(curve step).1| (curve step).2 axis) speed 0 := by
    simpa only [Function.comp_def,Pi.smul_apply',joinCLM_apply,base,location,radialRate,speed,radial,time,axial] using whole
  have estimate := small _ speed rfl speedDer
  have radPos : 0 < radial := warp_pos _
  have partition : radial^2+axial^2=1 := warp_sq_add_tanh_sq time
  have speedNorm : ‖speed‖ = radial * length vel := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg radPos.le (Contact.len_nonneg _))).mp
    have orth : ⟪vel.2, point.2⟫_ℝ = 0 := (real_inner_comm ..).trans tangent
    rw [show ‖speed‖ ^ 2 = _ from join_sq _ _,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right]
    simp only [orth,mul_zero,add_zero]
    simp only [norm_smul,Real.norm_eq_abs,unit,unitPoint,mul_one,mul_pow,sq_abs,
      Contact.len_sq,Contact.pair_self]
    have rateSq : rate ^ 2 = vel.1 ^ 2 := by rw [← sq_abs rate,rateEq,sq_abs]
    dsimp only [radialRate]
    linear_combination radial^2*rate^2*partition + radial^2*rateSq
  have scalarEq : scalar dim speed = radial * (vel.2 (Fin.last 5) - axial * rate * point.2 (Fin.last 5)) := by
    rw [show speed = _ from rfl, scalar_join]
    change radial * vel.2 (Fin.last 5) + (-(radial*axial)*rate) * point.2 (Fin.last 5) = _
    ring
  rw [speedNorm,scalarEq,abs_mul,abs_of_pos radPos] at estimate
  have step : |vel.2 (Fin.last 5) - axial * rate * point.2 (Fin.last 5)| ≤ eps * length vel :=
    (mul_le_mul_iff_right₀ radPos).mp (by simpa only [mul_left_comm] using estimate)
  have axBound : |axial| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg radial]
  have drift : |axial * rate * point.2 (Fin.last 5)| ≤ |point.2 (Fin.last 5)| * length vel := by
    rw [abs_mul, abs_mul,rateEq,mul_comm |point.2 _|]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) axBound).trans (first_le_length _)) (abs_nonneg _)
  calc |vel.2 (Fin.last 5)| = |(vel.2 (Fin.last 5) - axial * rate * point.2 (Fin.last 5)) + axial * rate * point.2 (Fin.last 5)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans ((add_le_add step drift).trans (by rw [add_mul]))

end Cartan.BindingLevelPhysicalVelocity
