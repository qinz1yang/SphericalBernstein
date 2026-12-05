import Mathlib

noncomputable section

namespace Cartan.UniformFirstHolderFamilies

open scoped NNReal

variable {Index Base Left Right Target : Type*}
  [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [NormedAddCommGroup Left] [NormedSpace ℝ Left]
  [NormedAddCommGroup Right] [NormedSpace ℝ Right]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {exponent : ℝ}

def BoundedHolder (exponent : ℝ) (field : Index → Base → Target) : Prop :=
  ∃ cap : ℝ, 0 ≤ cap ∧ (∀ label point, ‖field label point‖ ≤ cap) ∧
    ∀ label point other, ‖field label point - field label other‖ ≤ cap * ‖point - other‖ ^ exponent

namespace BoundedHolder

theorem of_bounds {field : Index → Base → Target} {size variation : ℝ}
    (bounded : ∀ label point, ‖field label point‖ ≤ size)
    (holder : ∀ label point other,
      ‖field label point - field label other‖ ≤ variation * ‖point - other‖ ^ exponent) :
    BoundedHolder exponent field := by
  refine ⟨max 0 (max size variation), le_max_left _ _,
    fun label point => (bounded label point).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro label point other
  exact (holder label point other).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))

theorem of_lipschitz {field : Index → Base → Target} {size : ℝ} {lip : ℝ≥0}
    (nonneg : 0 ≤ exponent) (atMostOne : exponent ≤ 1)
    (bounded : ∀ label point, ‖field label point‖ ≤ size) (lipschitz : ∀ label, LipschitzWith lip (field label)) :
    BoundedHolder exponent field := by
  apply of_bounds (variation := max (lip : ℝ) (2 * size)) bounded
  intro label point other
  rcases le_total ‖point - other‖ 1 with near | far
  · have estimate := (lipschitz label).dist_le_mul point other
    rw [dist_eq_norm, dist_eq_norm] at estimate
    exact estimate.trans (mul_le_mul (le_max_left _ _)
      (Real.self_le_rpow_of_le_one (norm_nonneg _) near atMostOne) (norm_nonneg _)
      (lip.coe_nonneg.trans (le_max_left _ _)))
  · have bound := add_le_add (bounded label point) (bounded label other)
    have nonnegSize := (norm_nonneg _).trans (bounded label point)
    calc
      ‖field label point - field label other‖ ≤ 2 * size := (norm_sub_le _ _).trans (by linarith)
      _ ≤ max (lip : ℝ) (2 * size) * ‖point - other‖ ^ exponent := by
        simpa only [mul_one] using mul_le_mul (le_max_right (lip : ℝ) (2 * size))
          (Real.one_le_rpow far nonneg) zero_le_one (lip.coe_nonneg.trans (le_max_left _ _))

theorem fixed {field : Base → Target} (nonneg : 0 ≤ exponent) (atMostOne : exponent ≤ 1)
    (regular : ContDiff ℝ 1 field) (compact : HasCompactSupport field) :
    BoundedHolder exponent (fun _ : Index => field) := by
  obtain ⟨size, bound⟩ := compact.exists_bound_of_continuous regular.continuous
  obtain ⟨lip, lipschitz⟩ := regular.lipschitzWith_of_hasCompactSupport compact (by decide)
  exact of_lipschitz nonneg atMostOne (fun _ => bound) (fun _ => lipschitz)

theorem add {left right : Index → Base → Target} (first : BoundedHolder exponent left)
    (second : BoundedHolder exponent right) :
    BoundedHolder exponent (fun label point => left label point + right label point) := by
  obtain ⟨aCap, _, aSize, aVar⟩ := first
  obtain ⟨bCap, _, bSize, bVar⟩ := second
  apply of_bounds (size := aCap + bCap) (variation := aCap + bCap)
  · intro label point
    exact (norm_add_le _ _).trans (add_le_add (aSize label point) (bSize label point))
  · intro label point other
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (aVar label point other) (bVar label point other))

theorem bilinear {left : Index → Base → Left} {right : Index → Base → Right}
    (first : BoundedHolder exponent left) (second : BoundedHolder exponent right)
    (op : Left →L[ℝ] Right →L[ℝ] Target) :
    BoundedHolder exponent (fun label point => op (left label point) (right label point)) := by
  obtain ⟨aCap, _, aSize, aVar⟩ := first
  obtain ⟨bCap, _, bSize, bVar⟩ := second
  apply of_bounds (size := ‖op‖ * aCap * bCap) (variation := 2 * ‖op‖ * aCap * bCap)
  · intro label point
    exact op.le_of_opNorm₂_le_of_le le_rfl (aSize label point) (bSize label point)
  · intro label point other
    let scale := ‖point - other‖ ^ exponent
    have decomp : op (left label point) (right label point) - op (left label other) (right label other) =
        op (left label point - left label other) (right label point) +
          op (left label other) (right label point - right label other) := by simp [map_sub, sub_add_sub_cancel]
    calc
      _ = _ := congrArg norm decomp
      _ ≤ _ := norm_add_le _ _
      _ ≤ ‖op‖ * (aCap * scale) * bCap + ‖op‖ * aCap * (bCap * scale) :=
        add_le_add (op.le_of_opNorm₂_le_of_le le_rfl (aVar label point other) (bSize label point))
          (op.le_of_opNorm₂_le_of_le le_rfl (aSize label other) (bVar label point other))
      _ = _ := by dsimp [scale]; ring

end BoundedHolder

structure FirstOrder (exponent : ℝ) (field : Index → Base → Target) : Prop where
  regular : ∀ label, ContDiff ℝ 1 (field label)
  values : BoundedHolder exponent field
  derivs : BoundedHolder exponent (fun label => fderiv ℝ (field label))

namespace FirstOrder

theorem fixed {field : Base → Target} (nonneg : 0 ≤ exponent) (atMostOne : exponent ≤ 1)
    (regular : ContDiff ℝ 2 field) (compact : HasCompactSupport field) :
    FirstOrder exponent (fun _ : Index => field) :=
  ⟨fun _ => regular.of_le (by decide),
    BoundedHolder.fixed nonneg atMostOne (regular.of_le (by decide)) compact,
    BoundedHolder.fixed nonneg atMostOne (regular.fderiv_right (by decide)) (compact.fderiv ℝ)⟩

theorem add {left right : Index → Base → Target} (first : FirstOrder exponent left)
    (second : FirstOrder exponent right) : FirstOrder exponent (fun label point => left label point + right label point) := by
  refine ⟨fun label => (first.regular label).add (second.regular label), first.values.add second.values, ?_⟩
  convert first.derivs.add second.derivs using 1
  funext label point
  exact fderiv_fun_add ((first.regular label).differentiable (by decide) point)
    ((second.regular label).differentiable (by decide) point)

theorem mul {left right : Index → Base → ℝ} (first : FirstOrder exponent left)
    (second : FirstOrder exponent right) : FirstOrder exponent (fun label point => left label point * right label point) := by
  refine ⟨fun label => (first.regular label).mul (second.regular label),
    first.values.bilinear second.values (ContinuousLinearMap.mul ℝ ℝ), ?_⟩
  have derivCtrl := (first.values.bilinear second.derivs (ContinuousLinearMap.lsmul ℝ ℝ)).add
    (second.values.bilinear first.derivs (ContinuousLinearMap.lsmul ℝ ℝ))
  convert derivCtrl using 1
  funext label point
  exact fderiv_fun_mul ((first.regular label).differentiable (by decide) point)
    ((second.regular label).differentiable (by decide) point)

theorem finite_sum {Key : Type*} (keys : Finset Key) (field : Key → Index → Base → Target)
    (bounds : ∀ key, FirstOrder exponent (field key)) :
    FirstOrder exponent (fun label point => ∑ key ∈ keys, field key label point) := by
  classical
  induction keys using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => contDiff_const, ⟨0, le_rfl, by simp, by simp⟩, ⟨0, le_rfl, by simp, by simp⟩⟩
  | insert key keys fresh previous =>
    simpa only [Finset.sum_insert fresh] using (bounds key).add previous

end FirstOrder
end Cartan.UniformFirstHolderFamilies
