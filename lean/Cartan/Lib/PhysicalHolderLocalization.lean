import Cartan.Lib.LocalHolderJetCalculus
import Cartan.Lib.PhysicalDistanceSchauder

noncomputable section

namespace Cartan.PhysicalHolderLocalization

open Set Metric Function DivergenceJets PhysicalDistanceSchauder PhysicalDistanceHomotopy
open DifferentialGeometry.Analysis.Schauder
open scoped ContDiff

theorem compact_local_jetBound {dim order : ℕ} {field : Height dim}
    (regular : LocalHolder order (1 / 8) field univ) (supp : HasCompactSupport field) :
    ∃ cap, jetBound dim order cap field := by
  have smooth := contDiffOn_univ.mp regular.1
  have bounds (j : Fin (order + 1)) : ∃ cap, ∀ x, ‖iteratedFDeriv ℝ j.val field x‖ ≤ cap :=
    (supp.iteratedFDeriv j.val).exists_bound_of_continuous
      (smooth.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt))
  choose caps controlled using bounds
  let cap := ∑ j, |caps j|
  have jet (j : ℕ) (hj : j ≤ order) (x) : ‖iteratedFDeriv ℝ j field x‖ ≤ cap := by
    let idx : Fin (order + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (controlled idx x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |caps i|) (fun i _ => abs_nonneg _) (Finset.mem_univ idx)))
  let topJet := iteratedFDeriv ℝ order field
  obtain ⟨radius, contains⟩ := supp.isCompact.isBounded.subset_closedBall (0 : Vec (dim + 6))
  let box := closedBall (0 : Vec (dim + 6)) (radius + 1)
  obtain ⟨localCap, holder⟩ := regular.2 box (isCompact_closedBall ..) (subset_univ _)
  let total := max (max cap (2 * cap)) localCap
  have first : cap ≤ total := le_trans (le_max_left ..) (le_max_left ..)
  have nonneg : 0 ≤ total := (norm_nonneg _).trans ((jet order le_rfl 0).trans first)
  refine ⟨total, regular.1, fun j hj x _ => (jet j hj x).trans first, ?_⟩
  intro x _ y _
  change ‖topJet x - topJet y‖ ≤ total * ‖x - y‖ ^ (1 / 8 : ℝ)
  by_cases far : 1 ≤ ‖x - y‖
  · have both := (norm_sub_le (topJet x) (topJet y)).trans (add_le_add (jet order le_rfl x) (jet order le_rfl y))
    have twice : cap + cap ≤ total := by
      rw [← two_mul]
      exact le_trans (le_max_right cap (2 * cap)) (le_max_left _ localCap)
    exact both.trans (twice.trans (le_mul_of_one_le_right nonneg (Real.one_le_rpow far (by norm_num))))
  · have near : dist x y < 1 := lt_of_not_ge far
    have inside (p) (hp : topJet p ≠ 0) : dist p 0 ≤ radius :=
      contains (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := field) order hp)
    by_cases both : topJet x = 0 ∧ topJet y = 0
    · rw [both.1, both.2, sub_zero, norm_zero]
      exact mul_nonneg nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    · have mems : x ∈ box ∧ y ∈ box := by
        change dist x 0 ≤ radius + 1 ∧ dist y 0 ≤ radius + 1
        have xy := dist_triangle_left y 0 x
        have yx := dist_triangle_left x 0 y
        rw [dist_comm y x] at yx
        by_cases hx : topJet x = 0
        · have hy := inside y (fun h => both ⟨hx, h⟩)
          constructor <;> linarith
        · have hx' := inside x hx
          constructor <;> linarith
      exact (holder x mems.1 y mems.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem cutoff_comp_jetBound {dim order : ℕ} (degree : order ≤ 2) {field : Height dim} {cap : ℝ}
    (bounded : jetBound dim order cap field) {foot : Vec (dim + 6) → Vec (dim + 6)}
    (footReg : ContDiff ℝ 4 foot) {cut : Height dim} (cutReg : ContDiff ℝ ∞ cut)
    (support : HasCompactSupport cut) : ∃ bound, jetBound dim order bound (fun x => cut x * field (foot x)) := by
  have hs : (order + 1 : ℕ) ≤ 4 := by omega
  have footHolder : LocalHolder order (1 / 8) foot univ :=
    localHolder_of_succ isOpen_univ (by norm_num) (by norm_num)
      ((footReg.of_le (by exact_mod_cast hs)).contDiffOn)
  have fieldHolder : LocalHolder order (1 / 8) field univ :=
    ⟨bounded.regular, fun _ _ _ => ⟨cap, fun x _ y _ => bounded.holder x (mem_univ _) y (mem_univ _)⟩⟩
  have pull : LocalHolder order (1 / 8) (field ∘ foot) univ :=
    isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) isOpen_univ isOpen_univ
      (mapsTo_univ _ _) (Or.inr (Or.inl ((footReg.of_le (by decide)).contDiffOn)))
      footHolder.1 footHolder.2 fieldHolder.1 fieldHolder.2
  have cutHolder : LocalHolder order (1 / 8) cut univ :=
    localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) ((cutReg.of_le (by simp)).contDiffOn)
  apply compact_local_jetBound _ support.mul_right
  exact isLocallyHolderCk_bilinear _ _ _ _ _ _ (ContinuousLinearMap.mul ℝ ℝ) cut (field ∘ foot) univ
    (by norm_num) (by norm_num) isOpen_univ cutHolder.1 cutHolder.2 pull.1 pull.2

end Cartan.PhysicalHolderLocalization
