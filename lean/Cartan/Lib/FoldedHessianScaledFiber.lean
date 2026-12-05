import Cartan.Lib.FoldedHessianMixedFiberJets
import Cartan.Lib.FoldedHessianFiberMajorant
import Cartan.Spec.folded_chamber_scaled_fiber_budget

noncomputable section

namespace Cartan.FoldedHessianScaledFiber

open Set FoldedContactBlockBudget FoldedChamberHessianFiber FoldedHessianStretchJets FoldedHessianCovectorJets
open FoldedHessianMixedFiberJets FoldedHessianRadicalJets FoldedHessianFiberMajorant

private theorem smul_bound {scalar scalarBound bound : ℝ} {vec : Vec 2} (hs : Mag scalar scalarBound) (hv : ‖vec‖ ≤ bound) :
    ‖scalar • vec‖ ≤ scalarBound * bound := by
  rw [norm_smul]; exact mul_le_mul hs hv (norm_nonneg _) ((abs_nonneg _).trans hs)

private theorem add_bound {left right : Vec 2} {aa bb : ℝ} (hl : ‖left‖ ≤ aa) (hr : ‖right‖ ≤ bb) :
    ‖left+right‖ ≤ aa+bb := (norm_add_le ..).trans (add_le_add hl hr)

theorem variation_bound {fiber : Fiber} (box : fiber.WithinBudget) {angle step : ℝ} {slope ray : Vec 2}
    (ha : |angle| ≤ heightGate) (hs : ‖slope‖ ≤ slopeGate) (hk : |step| ≤ heightGate) (hr : ‖ray‖ ≤ slopeGate)
    (value : ℝ) (dir : Vec 2) : |variation fiber angle slope step ray value dir| ≤
      (790 * heightGate + 350 * slopeGate) * (value ^ 2 + ‖dir‖ ^ 2) := by
  let lin := transport fiber angle
  let vol := product fiber.curv angle
  let pos := point fiber angle slope
  let along := tangent fiber angle slope step ray
  let vel := tangent fiber angle slope value dir
  let acc := acceleration fiber angle slope value dir
  let cross := mixed fiber angle slope step ray value dir
  let jerk := mixedAcceleration fiber angle slope step ray value dir
  let magnitude := |value|
  let length := ‖dir‖
  have hstep : Mag step heightGate := hk
  have hval : Mag value magnitude := le_rfl
  have two : Mag 2 2 := by norm_num [Mag]
  have mat₀ (vec : Vec 2) : ‖lin.val vec‖ ≤ 131/100 * ‖vec‖ := (transport_bounds box ha vec).1
  have mat₁ (vec : Vec 2) {bound : ℝ} (small : ‖vec‖ ≤ bound) : ‖lin.vel vec‖ ≤ 71/10 * bound :=
    (transport_bounds box ha vec).2.1.trans (mul_le_mul_of_nonneg_left small (by norm_num))
  have mat₂ (vec : Vec 2) {bound : ℝ} (small : ‖vec‖ ≤ bound) : ‖lin.acc vec‖ ≤ 74 * bound :=
    (transport_bounds box ha vec).2.2.1.trans (mul_le_mul_of_nonneg_left small (by norm_num))
  have mat₃ : ‖lin.jerk slope‖ ≤ 1200 * slopeGate :=
    (transport_bounds box ha slope).2.2.2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have smallPoint : ‖pos‖ ≤ 17/20 := (add_bound (offset_bound box) (mat₀ slope)).trans
    (by unfold slopeGate at hs; linarith only [hs])
  have boundAlong : ‖along‖ ≤ tangentBound heightGate slopeGate := add_bound
    (smul_bound hstep (mat₁ slope hs)) ((mat₀ ray).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
  have boundVel : ‖vel‖ ≤ tangentBound magnitude length := add_bound (smul_bound hval (mat₁ slope hs)) (mat₀ dir)
  have boundAcc : ‖acc‖ ≤ accelerationBound magnitude length := add_bound (smul_bound hval.sq (mat₂ slope hs))
    (smul_bound (two.mul hval) (mat₁ dir le_rfl))
  have boundCross : ‖cross‖ ≤ mixedBound magnitude length := add_bound
    (add_bound (smul_bound (hval.mul hstep) (mat₂ slope hs)) (smul_bound hval (mat₁ ray hr))) (smul_bound hstep (mat₁ dir le_rfl))
  have boundJerk : ‖jerk‖ ≤ jerkBound magnitude length := add_bound
    (add_bound (smul_bound (hval.sq.mul hstep) mat₃) (smul_bound hval.sq (mat₂ ray hr)))
    (smul_bound ((two.mul hval).mul hstep) (mat₂ dir le_rfl))
  have rootBound : Mag (root pos) (4/3) := by
    rw [Mag,abs_of_pos (lt_of_lt_of_le zero_lt_one (root_ge pos))]
    apply (sq_le_sq₀ ((by norm_num : (0:ℝ) ≤ 1).trans (root_ge _)) (by norm_num : (0:ℝ) ≤ 4/3)).mp
    rw [root_sq]; linarith only [pow_le_pow_left₀ (norm_nonneg pos) smallPoint 2]
  have oneBlock {vec : Vec 2} {bd : ℝ} (bound : ‖vec‖ ≤ bd) : Mag (first pos vec) (2/3 * bd) :=
    (first_small smallPoint vec).trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  have twoBlock {one two : Vec 2} {left right : ℝ} (hl : ‖one‖ ≤ left) (hr : ‖two‖ ≤ right) :
      Mag (second pos one two) (2 * left * right) :=
    (second_bound pos one two).trans (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hr (norm_nonneg _)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans hl)))
  have threeBlock : Mag (third pos along vel vel) (6*tangentBound heightGate slopeGate*tangentBound magnitude length*tangentBound magnitude length) := by
    apply (third_bound ..).trans
    have alongPos := (norm_nonneg _).trans boundAlong
    have velPos := (norm_nonneg _).trans boundVel
    gcongr
  have vp : Mag vol.val (1001/1000) := (product_bounds box ha).1
  have vd : Mag vol.vel (102/10) := (product_bounds box ha).2.1
  have va : Mag vol.acc 107 := (product_bounds box ha).2.2.1
  have vj : Mag vol.jerk 1200 := (product_bounds box ha).2.2.2
  have heightTerm := (((vj.mul hstep).mul hval.sq).mul rootBound).add ((va.mul hval.sq).mul (oneBlock boundAlong))
  have mixedTerm := (((two.mul (va.mul hstep)).mul hval).mul (oneBlock boundVel)).add
    (((two.mul vd).mul hval).mul ((twoBlock boundAlong boundVel).add (oneBlock boundCross)))
  have slopeTerm := ((vd.mul hstep).mul ((twoBlock boundVel boundVel).add (oneBlock boundAcc))).add
    (vp.mul (((threeBlock.add (twoBlock boundCross boundVel)).add (twoBlock boundVel boundCross)).add
      ((twoBlock boundAlong boundAcc).add (oneBlock boundJerk))))
  have total := (heightTerm.add mixedTerm).add slopeTerm
  have rg := ratio_ge fiber
  unfold variation
  rw [abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one rg)]
  apply (div_le_self (abs_nonneg _) rg).trans
  have calcBound : majorant magnitude length ≤ (790 * heightGate + 350 * slopeGate) * (value^2 + ‖dir‖^2) :=
    by simpa only [magnitude,length,sq_abs] using majorant_le magnitude length
  exact total.trans_le calcBound

theorem scaled_fiber : Spec.folded_chamber_scaled_fiber_budget := by
  intro fiber box step hk ray hr scale hscale value dir
  have small {time : ℝ} (ht : time ∈ Icc (0:ℝ) 1) : |time*step| ≤ heightGate ∧ ‖time • ray‖ ≤ slopeGate := by
    rw [abs_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ⟨(mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by simpa using hk),
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hr)⟩
  have regular {time : ℝ} (ht : time ∈ Icc (0:ℝ) 1) : (factor (fiber.curv 0) (time*step)).val ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 999999/1000000) (factor_bounds box (small ht).1 0).1).ne'
  let path := fun time : ℝ => FoldedHessianMixedFiberJets.quadratic fiber (time*step) (time • ray) value dir
  let change := fun time : ℝ => variation fiber (time*step) (time • ray) step ray value dir
  have diff (time : ℝ) (ht : time ∈ Icc (0:ℝ) 1) : HasDerivWithinAt path (change time) (Icc 0 1) time := by
    have angular : HasDerivAt (fun arg : ℝ => arg*step) step time := by simpa using (hasDerivAt_id' time).mul_const step
    have cov : HasDerivAt (fun arg : ℝ => arg • ray) ray time := by simpa using (hasDerivAt_id' time).smul_const ray
    exact (quadratic_deriv (angle := fun arg => arg*step) (slope := fun arg => arg • ray)
      (transport_regular (regular ht)) angular cov value dir).hasDerivWithinAt
  have bound (time : ℝ) (ht : time ∈ Ico (0:ℝ) 1) : ‖change time‖ ≤ (790 * heightGate + 350 * slopeGate) * (value^2 + ‖dir‖^2) :=
    variation_bound box (small ⟨ht.1,ht.2.le⟩).1 (small ⟨ht.1,ht.2.le⟩).2 hk hr value dir
  have finish := norm_image_sub_le_of_norm_deriv_le_segment' diff bound scale hscale
  have nz : (factor (fiber.curv 0) 0).val ≠ 0 := by simp [factor]
  rw [hessian_eq (regular hscale),hessian_eq nz]
  simpa only [path,zero_mul,mul_zero,zero_smul,one_mul,mul_one,Real.norm_eq_abs,sub_zero,heightGate,slopeGate,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using finish

end Cartan.FoldedHessianScaledFiber
