import Cartan.Spec.round_box_sheet_composition_bounds
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set Metric
open scoped ContDiff

namespace Cartan.Proof

theorem round_box_sheet_composition_bounds : Cartan.Spec.round_box_sheet_composition_bounds := by
  classical
  intro dim box heights regular heightBounds order
  let domain : Set (Vec (dim + 4) × ℝ) := ball 0 4 ×ˢ Ioo (-2) 2
  let carrier : Set (Vec (dim + 4) × ℝ) := closedBall 0 2 ×ˢ Icc (-1) 1
  have domainOpen : IsOpen domain := isOpen_ball.prod isOpen_Ioo
  have carrierCompact : IsCompact carrier := (isCompact_closedBall _ _).prod isCompact_Icc
  have inside : carrier ⊆ domain := by
    intro site member
    exact ⟨closedBall_subset_ball (by norm_num : (2 : ℝ) < 4) member.1,
      lt_of_lt_of_le (by norm_num : (-2 : ℝ) < -1) member.2.1,
      lt_of_le_of_lt member.2.2 (by norm_num : (1 : ℝ) < 2)⟩
  have outerBounds (degree : ℕ) : ∃ cap : ℝ, ∀ site ∈ carrier,
      ‖iteratedFDerivWithin ℝ degree box.place domain site‖ ≤ cap :=
    carrierCompact.exists_bound_of_continuousOn
      ((box.smooth.continuousOn_iteratedFDerivWithin (by simp) domainOpen.uniqueDiffOn).mono inside)
  have identitySmooth : ContDiff ℝ ∞ (id : Vec (dim + 4) → Vec (dim + 4)) := contDiff_id
  have identityBounds (degree : ℕ) : ∃ cap : ℝ, ∀ base ∈ closedBall (0 : Vec (dim + 4)) 2,
      ‖iteratedFDeriv ℝ degree id base‖ ≤ cap :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (identitySmooth.continuous_iteratedFDeriv (by simp)).continuousOn
  choose outerCap outerEstimate using outerBounds
  choose heightCap heightEstimate using heightBounds
  choose identityCap identityEstimate using identityBounds
  have finiteBound (values : ℕ → ℝ) : ∃ cap : ℝ, ∀ degree ≤ order, values degree ≤ cap := by
    obtain ⟨cap, hcap⟩ := (((Finset.range (order + 1)).finite_toSet).image values).bddAbove
    exact ⟨cap, fun degree allowed => hcap ⟨degree, Finset.mem_range.mpr (Nat.lt_succ_of_le allowed), rfl⟩⟩
  obtain ⟨outer, outerLe⟩ := finiteBound outerCap
  obtain ⟨inner, innerLe⟩ := finiteBound (fun degree => max (identityCap degree) (heightCap degree))
  let scale := max 1 inner
  refine ⟨(order.factorial : ℝ) * outer * scale ^ order, ?_⟩
  intro index base member
  let graph := fun point : Vec (dim + 4) => (point, heights index point)
  have smaller : ball (0 : Vec (dim + 4)) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have graphInside : MapsTo graph (ball 0 2) carrier := fun point hit =>
    ⟨ball_subset_closedBall hit, abs_le.mp ((regular index).2 point (smaller hit))⟩
  have heightSmooth := (regular index).1.mono smaller
  have graphSmooth : ContDiffOn ℝ ∞ graph (ball 0 2) := identitySmooth.contDiffOn.prodMk heightSmooth
  change ‖iteratedFDeriv ℝ order (box.place ∘ graph) base‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen order isOpen_ball member]
  apply norm_iteratedFDerivWithin_comp_le box.smooth graphSmooth (by simp)
    domainOpen.uniqueDiffOn isOpen_ball.uniqueDiffOn (fun point hit => inside (graphInside hit)) member
  · intro degree allowed
    exact (outerEstimate degree _ (graphInside member)).trans (outerLe degree allowed)
  · intro degree positive allowed
    rw [iteratedFDerivWithin_of_isOpen degree isOpen_ball member]
    change ‖iteratedFDeriv ℝ degree (fun point => (id point, heights index point)) base‖ ≤ _
    rw [iteratedFDeriv_prodMk identitySmooth.contDiffAt
      (heightSmooth.contDiffAt (isOpen_ball.mem_nhds member)) (by simp), ContinuousMultilinearMap.opNorm_prod]
    exact (max_le_max (identityEstimate degree base (ball_subset_closedBall member))
      (heightEstimate degree index base member)).trans <|
      (innerLe degree allowed).trans <| (le_max_right 1 inner).trans <|
        le_self_pow₀ (le_max_left 1 inner) (by omega)

end Cartan.Proof
