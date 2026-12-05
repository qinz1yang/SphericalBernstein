import Cartan.Lib.AngularBochnerDivergence

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

local notation "D" => fderiv ℝ
variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

theorem direction_normal_components (reg : Regular graph point) {vec : Point size} (hv : Tangent graph point vec) :
    pairing (radial point) (D (direction graph) point vec) = -inner ℝ vec.2 (direction graph point).2 ∧
      pairing (D (direction graph) point vec) (normal graph point) = -shape graph point vec (direction graph point) := by
  have hp := reg.direction_smooth.differentiableAt (by simp)
  have hn := reg.normal_smooth.differentiableAt (by simp)
  have first := hv.deriv_congr reg (Contact.pair_diff radial_diff hp) (differentiableAt_const (0 : ℝ)) (by
    filter_upwards [reg.near] with pos near mem using (near mem).direction_tangent.pair_radial)
  have second := hv.deriv_congr reg (Contact.pair_diff hp hn) (differentiableAt_const (0 : ℝ)) (by
    filter_upwards [reg.near] with pos near mem using (near mem).direction_tangent.orth)
  rw [Contact.pair_deriv radial_diff hp, radial_deriv, dot_radial vec] at first
  rw [Contact.pair_deriv hp hn, dot_comm (direction graph point) (D (normal graph) point vec)] at second
  simp only [fderiv_const_apply, zero_apply] at first second
  unfold shape
  constructor <;> linarith

theorem direction_deriv_split (reg : Regular graph point) {vec : Point size} (hv : Tangent graph point vec) :
    D (direction graph) point vec = extend graph (D (direction graph) point vec) point +
      bend graph point vec (direction graph point) := by
  obtain ⟨hr, hn⟩ := direction_normal_components reg hv
  rw [extend_eq reg, hr, hn, bend]; simp only [neg_smul]; abel

def energyForce (graph : LevelGraph size) (scale : ℝ) (pos : Point size) : Point size :=
  D (direction graph) pos (direction graph pos) + (scale ^ 2 * graph.distance pos) • direction graph pos

theorem energyForce_smooth (reg : Regular graph point) (scale : ℝ) : ContDiffAt ℝ ∞ (energyForce graph scale) point :=
  (((reg.direction_smooth.fderiv_right (m := ∞) (by simp)).clm_apply reg.direction_smooth).add
    ((contDiffAt_const.mul reg.distance_smooth).smul reg.direction_smooth))

theorem energy_pair (reg : Regular graph point) (scale : ℝ) {vec : Point size} (hv : Tangent graph point vec) :
    pairing (graph.surfaceGrad (graph.slopeEnergy scale) point) vec = pairing (energyForce graph scale point) vec := by
  have hp := reg.direction_smooth.differentiableAt (by simp)
  have hd := reg.distance_smooth.differentiableAt (by simp)
  have henergy : graph.slopeEnergy scale = fun pos =>
      (pairing (direction graph pos) (direction graph pos) + scale ^ 2 * (graph.distance pos * graph.distance pos)) / 2 := by
    funext pos
    rw [LevelGraph.slopeEnergy, LevelGraph.slope, length_sq, sq (graph.distance pos)]; rfl
  have hpSum := Contact.pair_diff hp hp
  have hdSq : DifferentiableAt ℝ (fun pos => graph.distance pos * graph.distance pos) point := hd.mul hd
  rw [hv.surface_apply ((smoothEnergy reg.mem reg.pos scale).differentiableAt (by simp)), henergy]
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (c := fun pos => pairing (direction graph pos) (direction graph pos) +
    scale ^ 2 * (graph.distance pos * graph.distance pos)) (hpSum.add (hdSq.const_mul _)),
    fderiv_fun_add (g := fun pos => scale ^ 2 * (graph.distance pos * graph.distance pos)) hpSum (hdSq.const_mul _),
    fderiv_const_mul hdSq, fderiv_fun_mul hd hd]
  simp only [smul_apply, add_apply, smul_eq_mul, Contact.pair_deriv hp hp, energyForce, dot_add_left, dot_smul_left]
  rw [dot_comm (direction graph point) (D (direction graph) point vec),
    surface_hessian_symm reg reg.distance_smooth hv reg.direction_tangent, ← hv.surface_apply hd]
  ring

theorem energy_time (reg : Regular graph point) (scale : ℝ) :
    (graph.surfaceGrad (graph.slopeEnergy scale) point).1 = (D (direction graph) point (direction graph point)).1 +
      shape graph point (direction graph point) (direction graph point) * (normal graph point).1 +
      (scale ^ 2 * graph.distance point) * (direction graph point).1 := by
  let gradE := graph.surfaceGrad (graph.slopeEnergy scale) point
  have he : Tangent graph point gradE := reg.extension _
  have h := energy_pair reg scale (reg.extension timeAxis)
  change pairing gradE (extend graph timeAxis point) = _ at h
  rw [dot_comm gradE _, he.pair_proj, dot_timeAxis] at h
  rw [extend_eq reg, show pairing (radial point) timeAxis = 0 by simp [radial], zero_smul, sub_zero, dot_timeAxis,
    dot_sub_right, dot_smul_right, dot_timeAxis_right, energyForce, dot_add_left, dot_smul_left, reg.direction_tangent.orth,
    mul_zero, add_zero, (direction_normal_components reg reg.direction_tangent).2] at h
  change gradE.1 = _
  change gradE.1 = (D (direction graph) point (direction graph point)).1 +
    (scale ^ 2 * graph.distance point) * (direction graph point).1 - _ * -_ at h
  linarith

theorem energy_force_deriv (reg : Regular graph point) (scale : ℝ) (vec : Point size) :
    D (energyForce graph scale) point vec = D (D (direction graph)) point vec (direction graph point) +
      D (direction graph) point (D (direction graph) point vec) +
      (scale ^ 2 * graph.distance point) • D (direction graph) point vec +
      (scale ^ 2 * D graph.distance point vec) • direction graph point := by
  have hp := reg.direction_smooth.differentiableAt (by simp)
  have hd := reg.distance_smooth.differentiableAt (by simp)
  have hdd := (reg.direction_smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change D (fun pos => D (direction graph) pos (direction graph pos) +
      (scale ^ 2 * graph.distance pos) • direction graph pos) point vec = _
  rw [fderiv_fun_add (g := fun pos => (scale ^ 2 * graph.distance pos) • direction graph pos) (hdd.clm_apply hp) ((hd.const_mul _).smul hp),
    fderiv_fun_smul (c := fun pos => scale ^ 2 * graph.distance pos) (hd.const_mul _) hp, fderiv_const_mul hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Contact.eval_deriv hdd hp]
  abel

theorem bend_pair (reg : Regular graph point) (first second left right : Point size) :
    pairing (bend graph point first second) (bend graph point left right) =
      inner ℝ first.2 second.2 * inner ℝ left.2 right.2 +
      shape graph point first second * shape graph point left right := by
  have orth : pairing (radial point) (normal graph point) = 0 := (dot_radial _ _).trans (normal_mem reg.mem.2.1 _)
  have unit : pairing (radial point) (radial point) = 1 := by simp [pairing, radial, reg.mem.2.1]
  simp only [bend, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, unit, reg.normal_unit, orth,
    dot_comm (normal graph point) (radial point)]; ring

theorem bend_curvature_lower (reg : Regular graph point) {first second : Point size}
    (ha : Tangent graph point first) (hb : Tangent graph point second) :
    shape graph point first first * shape graph point second second - shape graph point first second ^ 2 ≤
      pairing (bend graph point first first) (bend graph point second second) -
      pairing (bend graph point second first) (bend graph point first second) := by
  rw [bend_pair reg, bend_pair reg, shape_symm reg hb ha, real_inner_comm first.2 second.2]
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm first.2 second.2) 2
  simp only [sq_abs, mul_pow] at hc
  simp only [real_inner_self_eq_norm_sq]
  nlinarith only [hc]

end Cartan.AngularCylinder.Bochner
