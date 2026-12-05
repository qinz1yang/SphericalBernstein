import Mathlib

noncomputable section

open Set Metric Filter
open scoped InnerProductSpace Topology ContDiff

namespace Cartan.CompactImmersionNormalChord

variable {Source Target : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]
  [FiniteDimensional ℝ Source] [NormedAddCommGroup Target] [InnerProductSpace ℝ Target]

private theorem directional_taylor {position : Source → Target} (smooth : ContDiff ℝ 2 position)
    (axis : Target) (start finish : Source) (perp : ⟪axis, fderiv ℝ position start (finish-start)⟫_ℝ = 0) :
    ∃ time ∈ Icc (0 : ℝ) 1, 2 * ⟪axis, position finish - position start⟫_ℝ =
      ⟪axis, fderiv ℝ (fderiv ℝ position) (AffineMap.lineMap start finish time) (finish-start) (finish-start)⟫_ℝ := by
  let path := AffineMap.lineMap (k := ℝ) start finish
  let disp := finish - start
  let field := fun time : ℝ => ⟪axis, position (path time)⟫_ℝ
  let rate := fun time : ℝ => ⟪axis, fderiv ℝ position (path time) disp⟫_ℝ
  have pdiff := smooth.differentiable (by norm_num)
  have ddiff := (smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have deriv1 (time : ℝ) : HasDerivAt field (rate time) time := by
    simpa [field, rate, disp] using (hasDerivAt_const time axis).inner ℝ
      ((pdiff (path time)).hasFDerivAt.comp_hasDerivAt time (AffineMap.hasDerivAt_lineMap ..))
  have deriv2 (time : ℝ) : deriv rate time = ⟪axis, fderiv ℝ (fderiv ℝ position) (path time) disp disp⟫_ℝ := by
    have step : HasDerivAt path disp time := AffineMap.hasDerivAt_lineMap
    have mapDer := ((ddiff (path time)).hasFDerivAt.comp_hasDerivAt time step)
    have ev := (ContinuousLinearMap.apply ℝ Target disp).hasFDerivAt.comp_hasDerivAt time mapDer
    change HasDerivAt (fun t => fderiv ℝ position (path t) disp) (fderiv ℝ (fderiv ℝ position) (path time) disp disp) time at ev
    simpa only [rate, inner_zero_left, add_zero] using ((hasDerivAt_const time axis).inner ℝ ev).deriv
  have pathSm : ContDiff ℝ 2 path := by dsimp [path, AffineMap.lineMap_apply_module']; fun_prop
  have sm : ContDiff ℝ 2 field := contDiff_const.inner ℝ (smooth.comp pathSm)
  obtain ⟨time, ht, eqn⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (zero_ne_one : (0:ℝ) ≠ 1) sm.contDiffOn
  have atZero := (deriv1 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc (zero_ne_one : (0:ℝ) ≠ 1)) 0 left_mem_uIcc)
  have zero : rate 0 = 0 := by simpa [rate, path, disp] using perp
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv field = rate from funext fun t => (deriv1 t).deriv, deriv2] at eqn
  rw [zero, uIcc_of_le zero_le_one] at atZero
  norm_num [taylorWithinEval_succ, iteratedDerivWithin_one, atZero] at eqn
  refine ⟨time, Ioo_subset_Icc_self (by simpa using ht), ?_⟩
  change _ = ⟪axis, fderiv ℝ (fderiv ℝ position) (path time) disp disp⟫_ℝ
  change field 1 - field 0 = _ at eqn
  rw [inner_sub_right]
  simpa [field, path] using (show 2 * (field 1 - field 0) = _ by linarith only [eqn])

private theorem directional_mean {position : Source → Target} (smooth : ContDiff ℝ 2 position)
    (axis : Target) (start finish : Source) : ∃ time ∈ Icc (0 : ℝ) 1,
      ⟪axis, position finish - position start⟫_ℝ =
      ⟪axis, fderiv ℝ position (AffineMap.lineMap start finish time) (finish-start)⟫_ℝ := by
  let field := fun time : ℝ => ⟪axis, position (AffineMap.lineMap start finish time)⟫_ℝ
  have derivative (time : ℝ) : HasDerivAt field
      ⟪axis, fderiv ℝ position (AffineMap.lineMap start finish time) (finish-start)⟫_ℝ time := by
    simpa [field] using (hasDerivAt_const time axis).inner ℝ
      (((smooth.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt time (AffineMap.hasDerivAt_lineMap ..))
  obtain ⟨time, ht, he⟩ := exists_deriv_eq_slope field zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (derivative t).continuousAt).continuousOn
    (fun t _ => (derivative t).differentiableAt.differentiableWithinAt)
  rw [(derivative time).deriv] at he
  exact ⟨time, Ioo_subset_Icc_self ht, by simpa [field, inner_sub_right] using he.symm⟩

theorem uniform_chord {sites : Set Source} (compact : IsCompact sites) {position normal : Source → Target}
    (smooth : ContDiff ℝ 2 position) (continuousNormal : Continuous normal)
    (rank : ∀ x ∈ sites, Function.Injective (fderiv ℝ position x))
    (perp : ∀ x ∈ sites, ∀ v, ⟪normal x, fderiv ℝ position x v⟫_ℝ = 0)
    {curvature bound : ℝ} (positive : 0 ≤ curvature) (slack : curvature < bound)
    (shape : ∀ x ∈ sites, ∀ v, |⟪normal x, fderiv ℝ (fderiv ℝ position) x v v⟫_ℝ| ≤ curvature * ‖fderiv ℝ position x v‖ ^ 2) :
    ∃ radius > 0, ∀ x ∈ sites, ∀ y, dist x y < radius →
      2 * |⟪normal x, position y - position x⟫_ℝ| ≤ bound * ‖position y - position x‖ ^ 2 := by
  let tan := fderiv ℝ position
  let hess := fderiv ℝ tan
  have tc : Continuous tan := smooth.continuous_fderiv (by norm_num)
  have hc : Continuous hess := (smooth.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  let test (p : (Source × Source) × (Source × Source)) :=
    |⟪normal p.1.1, hess p.2.1 p.1.2 p.1.2⟫_ℝ| * ‖tan p.1.1 p.1.2‖ ^ 2 <
      bound * ⟪tan p.1.1 p.1.2, tan p.2.2 p.1.2⟫_ℝ ^ 2
  have op : IsOpen {p | test p} := by unfold test; apply isOpen_lt <;> fun_prop
  let diag (p : Source × Source) := (p, (p.1,p.1))
  let units := sphere (0 : Source) 1
  have comp := (compact.prod (isCompact_sphere (0 : Source) 1)).image (show Continuous diag by dsimp [diag]; fun_prop)
  have nonzero {x v : Source} (hx : x ∈ sites) (hv : v ∈ units) : 0 < ‖tan x v‖ := by
    apply norm_pos_iff.mpr
    intro zero
    have eq := (injective_iff_map_eq_zero (tan x)).mp (rank x hx) v zero
    have nv := mem_sphere_zero_iff_norm.mp hv
    simpa [eq] using nv
  have subset : diag '' (sites ×ˢ units) ⊆ {p | test p} := by
    rintro _ ⟨⟨x,v⟩, ⟨hx,hv⟩, rfl⟩
    change |⟪normal x,hess x v v⟫_ℝ| * ‖tan x v‖ ^ 2 < bound * ⟪tan x v,tan x v⟫_ℝ ^ 2
    rw [real_inner_self_eq_norm_sq]
    have np := sq_pos_of_pos (nonzero hx hv)
    calc
      _ ≤ (curvature * ‖tan x v‖ ^ 2) * ‖tan x v‖ ^ 2 := mul_le_mul_of_nonneg_right (shape x hx v) np.le
      _ < _ := by rw [mul_assoc, ← sq]; exact mul_lt_mul_of_pos_right slack (sq_pos_of_pos np)
  obtain ⟨radius, hr, tube⟩ := comp.exists_thickening_subset_open op subset
  refine ⟨radius, hr, fun x hx y close => ?_⟩
  by_cases equal : y = x
  · simp [equal]
  let disp := y - x
  let scale := ‖disp‖
  let vel := scale⁻¹ • disp
  have hp : 0 < scale := norm_pos_iff.mpr (sub_ne_zero.mpr equal)
  have vu : vel ∈ units := mem_sphere_zero_iff_norm.mpr (by simp [vel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), scale, inv_mul_cancel₀ (ne_of_gt hp)])
  let axis := tan x vel
  have axisPos : 0 < ‖axis‖ := nonzero hx vu
  obtain ⟨s, hs, eqS⟩ := directional_taylor smooth (normal x) x y (perp x hx _)
  obtain ⟨t, ht, eqT⟩ := directional_mean smooth axis x y
  let path := AffineMap.lineMap (k := ℝ) x y
  have pathNear {time : ℝ} (hm : time ∈ Icc 0 1) : dist (path time) x < radius := by
    rw [show dist (path time) x = _ from dist_lineMap_left x y time, Real.norm_of_nonneg hm.1]
    exact (mul_le_of_le_one_left dist_nonneg hm.2).trans_lt close
  have near : ((x,vel),(path s,path t)) ∈ thickening radius (diag '' (sites ×ˢ units)) := by
    refine mem_thickening_iff.mpr ⟨diag (x,vel), ⟨(x,vel), ⟨hx,vu⟩, rfl⟩, ?_⟩
    simpa [diag, Prod.dist_eq, max_lt_iff, hr] using And.intro (pathNear hs) (pathNear ht)
  have ine : |⟪normal x,hess (path s) vel vel⟫_ℝ| * ‖axis‖ ^ 2 < bound * ⟪axis,tan (path t) vel⟫_ℝ ^ 2 := tube near
  have scaleVel : y-x = scale • vel := (smul_inv_smul₀ hp.ne' disp).symm
  change 2 * _ = ⟪normal x, hess (path s) (y-x) (y-x)⟫_ℝ at eqS
  change _ = ⟪axis, tan (path t) (y-x)⟫_ℝ at eqT
  rw [scaleVel] at eqS eqT
  simp only [map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_right] at eqS eqT
  have hsAbs := congrArg abs eqS
  simp only [abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hsAbs
  have cs := sq_le_sq₀ (abs_nonneg _) (mul_nonneg axisPos.le (norm_nonneg _)) |>.mpr (abs_real_inner_le_norm axis (position y-position x))
  rw [sq_abs, eqT, mul_pow, mul_pow] at cs
  have mulB := mul_le_mul_of_nonneg_left cs (positive.trans slack.le)
  have scaled := mul_lt_mul_of_pos_left ine (sq_pos_of_pos hp)
  apply le_of_mul_le_mul_right (a := ‖axis‖ ^ 2) _ (sq_pos_of_pos axisPos)
  rw [hsAbs]
  nlinarith only [mulB, scaled]

end Cartan.CompactImmersionNormalChord
