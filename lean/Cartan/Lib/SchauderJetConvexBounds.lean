import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set Cartan.EllipticRegularity
open scoped ContDiff

namespace Cartan.SchauderJetConvexBounds

variable {dim : ℕ} {domain : Set (DivergenceJets.Space dim)}
  {value : DivergenceJets.Space dim → ℝ} {order index : ℕ} {beta cap : ℝ}

theorem holder_below_order (openSet : IsOpen domain) (convexSet : Convex ℝ domain)
    (betaNonneg : 0 ≤ beta) (betaLe : beta ≤ 1) (capNonneg : 0 ≤ cap)
    (smooth : ContDiffOn ℝ order value domain)
    (bound : ∀ degree ≤ order, ∀ point ∈ domain, ‖iteratedFDeriv ℝ degree value point‖ ≤ cap)
    (indexLt : index < order) : HolderJetBound domain index beta (2 * cap) value := by
  have capLe : cap ≤ 2 * cap := by linarith
  refine ⟨smooth.of_le (by exact_mod_cast indexLt.le), fun degree degreeLe point member =>
    (bound degree (degreeLe.trans indexLt.le) point member).trans capLe, ?_⟩
  intro point pointMem other otherMem
  by_cases near : ‖point - other‖ ≤ 1
  · have est := convexSet.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun arg mem => (smooth.contDiffAt (openSet.mem_nhds mem)).differentiableAt_iteratedFDeriv
        (show (index : ℕ∞ω) < order by exact_mod_cast indexLt))
      (fun arg mem => (norm_fderiv_iteratedFDeriv (𝕜 := ℝ)).le.trans
        (bound (index + 1) indexLt arg mem)) otherMem pointMem
    exact est.trans (mul_le_mul capLe (Real.self_le_rpow_of_le_one (norm_nonneg _) near betaLe)
      (norm_nonneg _) (by positivity))
  · have power := Real.one_le_rpow (le_of_not_ge near) betaNonneg
    calc
      _ ≤ ‖iteratedFDeriv ℝ index value point‖ + ‖iteratedFDeriv ℝ index value other‖ := norm_sub_le ..
      _ ≤ cap + cap := add_le_add (bound index indexLt.le point pointMem)
        (bound index indexLt.le other otherMem)
      _ ≤ 2 * cap * ‖point - other‖ ^ beta := by nlinarith [mul_nonneg capNonneg (sub_nonneg.mpr power)]

theorem all_orders_holder (openSet : IsOpen domain) (convexSet : Convex ℝ domain)
    (betaNonneg : 0 ≤ beta) (betaLe : beta ≤ 1) (capNonneg : 0 ≤ cap)
    (jet : HolderJetBound domain order beta cap value) (indexLe : index ≤ order) :
    HolderJetBound domain index beta (2 * cap) value := by
  rcases indexLe.eq_or_lt with rfl | smaller
  · have capLe : cap ≤ 2 * cap := by linarith
    exact ⟨jet.regular, fun degree degreeLe point member => (jet.bounded degree degreeLe point member).trans capLe,
      fun point member other otherMem => (jet.holder point member other otherMem).trans
        (mul_le_mul_of_nonneg_right capLe (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · exact holder_below_order openSet convexSet betaNonneg betaLe capNonneg jet.regular jet.bounded smaller

theorem compact_cutoff_jets (weight : DivergenceJets.Space dim → ℝ) (smooth : ContDiff ℝ 3 weight)
    (compact : HasCompactSupport weight) (betaNonneg : 0 ≤ beta) (betaLe : beta ≤ 1) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ index ≤ 2, HolderJetBound univ index beta cap weight := by
  classical
  have each (degree : Fin 4) : ∃ cap : ℝ, ∀ point, ‖iteratedFDeriv ℝ degree.val weight point‖ ≤ cap :=
    (smooth.continuous_iteratedFDeriv (by exact_mod_cast (show degree.val ≤ 3 by omega))).bounded_above_of_compact_support
      (compact.iteratedFDeriv _)
  choose caps estimates using each
  let bound := ∑ degree, |caps degree|
  have nonneg : 0 ≤ bound := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 * bound, by positivity, fun index indexLe => ?_⟩
  apply holder_below_order isOpen_univ convex_univ betaNonneg betaLe nonneg
    (order := 3) smooth.contDiffOn _ (by omega)
  intro degree degreeLe point _
  let key : Fin 4 := ⟨degree, by omega⟩
  exact (estimates key point).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun arg => |caps arg|) (fun _ _ => abs_nonneg _) (Finset.mem_univ key)))

end Cartan.SchauderJetConvexBounds
