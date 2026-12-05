import Cartan.Lib.UniformInteriorJets

noncomputable section

open Set Metric InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.DivergenceJets.Interior

variable {Index : Type} {dim : ℕ} {site : Index → Space dim} {exponent : ℝ}
  {First Target : Type} [NormedAddCommGroup First] [NormedSpace ℝ First]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] {order : ℕ}

theorem Jets.sub {first second : Index → Space dim → Target} (left : Jets site exponent order first)
    (right : Jets site exponent order second) : Jets site exponent order (fun idx pos => first idx pos - second idx pos) := by
  simpa [sub_eq_add_neg] using left.add (right.linear (-ContinuousLinearMap.id ℝ Target))

theorem Jets.prod {first : Index → Space dim → First} {second : Index → Space dim → Target}
    (left : Jets site exponent order first) (right : Jets site exponent order second) :
    Jets site exponent order (fun idx pos => (first idx pos, second idx pos)) := by
  simpa [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] using
    (left.linear (ContinuousLinearMap.inl ℝ First Target)).add (right.linear (ContinuousLinearMap.inr ℝ First Target))

theorem Jets.applyCLM {maps : Index → Space dim → First →L[ℝ] Target} {arg : Index → Space dim → First}
    (left : Jets site exponent order maps) (right : Jets site exponent order arg) :
    Jets site exponent order (fun idx pos => maps idx pos (arg idx pos)) :=
  left.bilinear right (ContinuousLinearMap.id ℝ (First →L[ℝ] Target))

theorem Jets.sum {Labels : Type} (indices : Finset Labels) (terms : Labels → Index → Space dim → Target)
    (all : ∀ index ∈ indices, Jets site exponent order (terms index)) :
    Jets site exponent order (fun idx pos => ∑ index ∈ indices, terms index idx pos) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using (Jets.const (site := site) (exponent := exponent) order (0 : Target))
  | insert index rest fresh previous =>
    simpa [Finset.sum_insert fresh] using (all index (by simp)).add
      (previous fun label member => all label (Finset.mem_insert_of_mem member))

theorem Jets.fderiv {family : Index → Space dim → Target} (jets : Jets site exponent (order + 1) family) :
    Jets site exponent order (fun idx => fderiv ℝ (family idx)) := by
  let rank := fun index : Fin dim => ContinuousLinearMap.smulRightL ℝ (Space dim) Target (EuclideanSpace.proj index)
  have sumReg := Jets.sum Finset.univ (fun index idx pos => rank index (coordinate family index idx pos))
    (fun index _ => (jets.2 index).linear (rank index))
  apply sumReg.congr (Near.all _)
  intro idx pos
  ext vec
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vec, map_sum]
  simp [sum_apply, rank, coordinate, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis]

theorem Jets.gradient {family : Index → Space dim → ℝ} (jets : Jets site exponent (order + 1) family) :
    Jets site exponent order (fun idx => gradient (family idx)) :=
  jets.fderiv.linear (toDual ℝ (Space dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem Jets.exists_iterated_bound {family : Index → Space dim → Target} (jets : Jets site exponent order family) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ idx, ‖iteratedFDeriv ℝ order (family idx) (site idx)‖ ≤ constant := by
  induction order generalizing Target with
  | zero =>
    obtain ⟨rad, pos, cap, capNonneg, bound⟩ := jets.base
    exact ⟨cap, capNonneg, fun idx => (norm_iteratedFDeriv_zero (𝕜 := ℝ)).trans_le
      (bound.bounded idx _ (mem_ball_self pos))⟩
  | succ order previous =>
    obtain ⟨cap, capNonneg, estimate⟩ := previous jets.fderiv
    exact ⟨cap, capNonneg, fun idx => (norm_iteratedFDeriv_fderiv (𝕜 := ℝ)).symm.trans_le (estimate idx)⟩

theorem Bounded.of_derivative_bound {family : Index → Space dim → Target} (positive : 0 < exponent) (lessOne : exponent ≤ 1)
    {cap : ℝ} (capNonneg : 0 ≤ cap) (controlled : Near site (fun idx pos =>
      ContDiffAt ℝ ∞ (family idx) pos ∧ ‖family idx pos‖ ≤ cap ∧ ‖fderiv ℝ (family idx) pos‖ ≤ cap)) :
    Bounded site exponent family := by
  obtain ⟨radius, radPos, all⟩ := controlled
  let size := min radius (1/2)
  have all' (idx) (pos) (member : pos ∈ ball (site idx) size) := all idx pos (ball_subset_ball (min_le_left ..) member)
  refine ⟨size, lt_min radPos (by norm_num), cap, capNonneg, fun idx pos mem => (all' idx pos mem).1,
    fun idx pos mem => (all' idx pos mem).2.1, ?_⟩
  intro idx pos member loc inside
  have est := (convex_ball (site idx) size).norm_image_sub_le_of_norm_fderiv_le
    (fun point mem => (all' idx point mem).1.differentiableAt (by simp)) (fun point mem => (all' idx point mem).2.2) inside member
  apply est.trans <| mul_le_mul_of_nonneg_left _ capNonneg
  by_cases eq : pos = loc
  · subst loc; simp [Real.zero_rpow positive.ne']
  have close : ‖pos - loc‖ ≤ 1 := by
    have triangle := dist_triangle pos (site idx) loc
    rw [dist_comm (site idx) loc] at triangle
    rw [← dist_eq_norm]
    have hl := mem_ball.mp member; have hr := mem_ball.mp inside
    have tiny : size ≤ 1/2 := min_le_right ..
    linarith
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (norm_pos_iff.mpr (sub_ne_zero.mpr eq)) close lessOne

theorem Jets.basePosition (order : ℕ) (positive : 0 < exponent) (lessOne : exponent ≤ 1)
    {cap : ℝ} (boundedSites : ∀ idx, ‖site idx‖ ≤ cap) : Jets site exponent order (fun _ pos => pos) := by
  have base : Bounded site exponent (fun _ pos => pos) := by
    apply Bounded.of_derivative_bound positive lessOne (cap := |cap| + 2) (by positivity)
    refine ⟨1, zero_lt_one, fun idx pos member => ⟨contDiffAt_id, ?_, ?_⟩⟩
    · have dist := mem_ball.mp member
      have tri := dist_triangle pos (site idx) 0
      simp only [dist_zero_right] at tri
      linarith [boundedSites idx, le_abs_self cap]
    · change ‖_root_.fderiv ℝ id pos‖ ≤ _
      rw [fderiv_id]
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Space dim), abs_nonneg cap]
  cases order with
  | zero => exact base
  | succ order =>
    refine ⟨base, fun index => (Jets.const order (axis index)).congr (Near.all ?_)⟩
    intro idx pos
    change _root_.fderiv ℝ id pos (axis index) = _
    simp

end Cartan.DivergenceJets.Interior
