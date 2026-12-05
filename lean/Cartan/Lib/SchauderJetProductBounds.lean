import Mathlib

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff

namespace Cartan.SchauderJetProductBounds

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem product_jet_bound {left right : Base → ℝ} {point : Base} {order : ℕ}
    {leftCap rightCap : ℝ} (leftReg : ContDiffAt ℝ order left point)
    (rightReg : ContDiffAt ℝ order right point) (leftNonneg : 0 ≤ leftCap)
    (leftBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index left point‖ ≤ leftCap)
    (rightBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index right point‖ ≤ rightCap) :
    ‖iteratedFDeriv ℝ order (left * right) point‖ ≤ 2 ^ order * leftCap * rightCap := by
  obtain ⟨leftSet, leftNhd, leftSmooth⟩ := leftReg.contDiffOn le_rfl (by simp)
  obtain ⟨rightSet, rightNhd, rightSmooth⟩ := rightReg.contDiffOn le_rfl (by simp)
  obtain ⟨region, inside, regionOpen, mem⟩ := mem_nhds_iff.mp (inter_mem leftNhd rightNhd)
  have est := norm_iteratedFDerivWithin_mul_le
    (leftSmooth.mono (inside.trans inter_subset_left))
    (rightSmooth.mono (inside.trans inter_subset_right)) regionOpen.uniqueDiffOn mem
    (le_rfl (a := (order : ℕ∞ω)))
  simp_rw [iteratedFDerivWithin_of_isOpen _ regionOpen mem] at est
  refine est.trans ?_
  calc
    _ ≤ ∑ index ∈ Finset.range (order + 1), (order.choose index : ℝ) * leftCap * rightCap := by
      apply Finset.sum_le_sum
      intro index indexMem
      apply mul_le_mul _ (rightBound _ (Nat.sub_le ..)) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (leftBound index (by simpa using indexMem)) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose order

private theorem product_jet_change {left right otherLeft otherRight : Base → ℝ}
    {point : Base} {order : ℕ} {leftCap rightCap leftError rightError : ℝ}
    (leftReg : ContDiffAt ℝ order left point) (rightReg : ContDiffAt ℝ order right point)
    (otherLeftReg : ContDiffAt ℝ order otherLeft point)
    (otherRightReg : ContDiffAt ℝ order otherRight point)
    (leftNonneg : 0 ≤ leftCap) (errorNonneg : 0 ≤ leftError)
    (leftBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index otherLeft point‖ ≤ leftCap)
    (rightBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index right point‖ ≤ rightCap)
    (leftDiff : ∀ index ≤ order,
      ‖iteratedFDeriv ℝ index left point - iteratedFDeriv ℝ index otherLeft point‖ ≤ leftError)
    (rightDiff : ∀ index ≤ order,
      ‖iteratedFDeriv ℝ index right point - iteratedFDeriv ℝ index otherRight point‖ ≤ rightError) :
    ‖iteratedFDeriv ℝ order (left * right) point -
      iteratedFDeriv ℝ order (otherLeft * otherRight) point‖ ≤
        2 ^ order * leftError * rightCap + 2 ^ order * leftCap * rightError := by
  have bounds {first second : Base → ℝ} {cap : ℝ}
      (firstReg : ContDiffAt ℝ order first point) (secondReg : ContDiffAt ℝ order second point)
      (diff : ∀ index ≤ order,
        ‖iteratedFDeriv ℝ index first point - iteratedFDeriv ℝ index second point‖ ≤ cap) :
      ∀ index ≤ order, ‖iteratedFDeriv ℝ index (first - second) point‖ ≤ cap := by
    intro index indexLe
    have castLe : (index : ℕ∞ω) ≤ order := by exact_mod_cast indexLe
    rw [iteratedFDeriv_sub_apply (firstReg.of_le castLe) (secondReg.of_le castLe)]
    exact diff index indexLe
  have identity : left * right - otherLeft * otherRight =
      (left - otherLeft) * right + otherLeft * (right - otherRight) := by ring
  rw [← iteratedFDeriv_sub_apply (f := left * right) (g := otherLeft * otherRight)
    (leftReg.mul rightReg) (otherLeftReg.mul otherRightReg),
    identity, iteratedFDeriv_add_apply (f := (left - otherLeft) * right)
      (g := otherLeft * (right - otherRight)) ((leftReg.sub otherLeftReg).mul rightReg)
      (otherLeftReg.mul (rightReg.sub otherRightReg))]
  exact (norm_add_le ..).trans (add_le_add
    (product_jet_bound (leftReg.sub otherLeftReg) rightReg errorNonneg
      (bounds leftReg otherLeftReg leftDiff) rightBound)
    (product_jet_bound otherLeftReg (rightReg.sub otherRightReg) leftNonneg leftBound
      (bounds rightReg otherRightReg rightDiff)))

theorem product_jet_variation {left right : Base → ℝ} {point other : Base} {order : ℕ}
    {leftCap rightCap leftError rightError : ℝ}
    (leftReg : ContDiffAt ℝ order left point) (rightReg : ContDiffAt ℝ order right point)
    (otherLeftReg : ContDiffAt ℝ order left other) (otherRightReg : ContDiffAt ℝ order right other)
    (leftNonneg : 0 ≤ leftCap) (errorNonneg : 0 ≤ leftError)
    (leftBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index left other‖ ≤ leftCap)
    (rightBound : ∀ index ≤ order, ‖iteratedFDeriv ℝ index right point‖ ≤ rightCap)
    (leftDiff : ∀ index ≤ order,
      ‖iteratedFDeriv ℝ index left point - iteratedFDeriv ℝ index left other‖ ≤ leftError)
    (rightDiff : ∀ index ≤ order,
      ‖iteratedFDeriv ℝ index right point - iteratedFDeriv ℝ index right other‖ ≤ rightError) :
    ‖iteratedFDeriv ℝ order (left * right) point - iteratedFDeriv ℝ order (left * right) other‖ ≤
      2 ^ order * leftError * rightCap + 2 ^ order * leftCap * rightError := by
  let shift (value : Base → ℝ) (base : Base) := fun arg : Base => value (arg + base)
  have reg {value : Base → ℝ} {base : Base} (smooth : ContDiffAt ℝ order value base) :
      ContDiffAt ℝ order (shift value base) 0 := by
    have atSum : ContDiffAt ℝ order value (0 + base) := by simpa
    exact atSum.comp 0 (contDiffAt_id.add contDiffAt_const)
  have shifted (value : Base → ℝ) (base : Base) (index : ℕ) :
      iteratedFDeriv ℝ index (shift value base) 0 = iteratedFDeriv ℝ index value base := by
    simp [shift, iteratedFDeriv_comp_add_right]
  have est := product_jet_change (reg leftReg) (reg rightReg) (reg otherLeftReg) (reg otherRightReg)
    leftNonneg errorNonneg (by simpa only [shifted] using leftBound)
    (by simpa only [shifted] using rightBound) (by simpa only [shifted] using leftDiff)
    (by simpa only [shifted] using rightDiff)
  change ‖iteratedFDeriv ℝ order (shift (left * right) point) 0 -
    iteratedFDeriv ℝ order (shift (left * right) other) 0‖ ≤ _ at est
  simpa only [shifted] using est

end Cartan.SchauderJetProductBounds
