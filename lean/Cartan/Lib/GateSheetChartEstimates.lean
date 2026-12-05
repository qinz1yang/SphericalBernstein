import Cartan.Lib.FoldedGateSheetLimits
import Cartan.Proof.divergence_first_jet_interior_estimates

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.GateSheetChartEstimates

open FoldedGateImages FoldedGateSheetLimits DivergenceJets

private theorem finite_cap (bounds : ℕ → ℝ) (order : ℕ) :
    ∃ cap : ℝ, 1 ≤ cap ∧ ∀ degree ≤ order, bounds degree ≤ cap := by
  induction order with
  | zero => exact ⟨max 1 (bounds 0), le_max_left .., fun degree low => Nat.le_zero.mp low ▸ le_max_right ..⟩
  | succ order previous =>
    obtain ⟨cap, positive, limits⟩ := previous
    refine ⟨max cap (bounds (order+1)), positive.trans (le_max_left ..), fun degree low => ?_⟩
    rcases Nat.lt_or_eq_of_le low with below | rfl
    · exact (limits degree (by omega)).trans (le_max_left ..)
    · exact le_max_right ..

theorem of_controlled_graphs {dim : ℕ} {surfaces : ℕ → Surface dim} {point : Sphere (dim+5)}
    (window : Window dim) (member : point.val ∈ window.region)
    (place : Vec (dim+4) × ℝ → Vec (dim+6)) (domain : Set (Vec (dim+4) × ℝ))
    (opened : IsOpen domain) (regular : ContDiffOn ℝ ∞ place domain)
    {firstBound buffer lower upper : ℝ} (nonneg : 0 ≤ firstBound) (bufferPos : 0 < buffer)
    (lowerPos : 0 < lower) (ordered : lower ≤ upper)
    (contained : closedBall (0 : Vec (dim+4)) 2 ×ˢ Icc (-firstBound) firstBound ⊆ domain)
    (bounds : ℕ → ℝ) (flux : ℕ → Jet (dim+4) → Vec (dim+4)) (source : ℕ → Jet (dim+4) → ℝ)
    (height : ℕ → Vec (dim+4) → ℝ)
    (controlled : ∀ᶠ index in atTop, ControlledEquation (ball 0 3) firstBound buffer lower upper
      bounds (flux index) (source index) (height index))
    (reads : ∀ᶠ index in atTop, ∀ base ∈ ball (0 : Vec (dim+4)) 2,
      place (base, height index base) ∈ Round.inSpace (surfaces index : Set _) ∧
        window.coordinate (place (base, height index base)) = base)
    (covers : ∀ᶠ index in atTop, Round.inSpace (surfaces index : Set _) ∩ window.region ⊆
      (fun base => place (base, height index base)) '' closedBall 0 1) :
    BoundedSheetsAt surfaces point := by
  let disk : Set (Vec (dim+4)) := ball 0 2
  let box := closedBall (0 : Vec (dim+4)) 2 ×ˢ Icc (-firstBound) firstBound
  let profile := fun (index : ℕ) (base : Vec (dim+4)) => (base, height index base)
  have inner : disk ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have boxMap {index : ℕ} (control : ControlledEquation (ball 0 3) firstBound buffer lower upper
      bounds (flux index) (source index) (height index)) : MapsTo (profile index) disk box :=
    fun base inside => ⟨ball_subset_closedBall inside, abs_le.mp (control.height base (inner inside))⟩
  have estimates := Proof.divergence_first_jet_interior_estimates (dim+4) (by omega) 0 2 3 firstBound
    buffer lower upper bounds (by norm_num) (by norm_num) nonneg bufferPos lowerPos ordered
  choose cap capNonneg capBounds using estimates
  have smoothed {index : ℕ} (control : ControlledEquation (ball 0 3) firstBound buffer lower upper
      bounds (flux index) (source index) (height index)) : ContDiffOn ℝ ∞ (height index) disk :=
    ((capBounds 0 _ _ _ control).1).mono inner
  have profileSmooth {index : ℕ} (control : ControlledEquation (ball 0 3) firstBound buffer lower upper
      bounds (flux index) (source index) (height index)) : ContDiffOn ℝ ∞ (profile index) disk :=
    contDiffOn_id.prodMk (smoothed control)
  refine ⟨window, fun index => place ∘ profile index, member, ?_, ?_⟩
  · filter_upwards [controlled, reads, covers] with index control read cover
    exact ⟨regular.comp (profileSmooth control) (fun base inside => contained (boxMap control inside)), read, cover⟩
  · intro order
    have placedBound (degree : ℕ) : ∃ bound : ℝ, ∀ site ∈ box, ‖iteratedFDeriv ℝ degree place site‖ ≤ bound :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn (fun site inside =>
        ((regular.contDiffAt (opened.mem_nhds (contained inside))).continuousAt_iteratedFDeriv
          (k := degree) (by simp)).continuousWithinAt)
    have idBound (degree : ℕ) : ∃ bound : ℝ, ∀ base ∈ closedBall (0 : Vec (dim+4)) 2,
        ‖iteratedFDeriv ℝ degree (id : Vec (dim+4) → _) base‖ ≤ bound :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn
        ((contDiff_id (𝕜 := ℝ) (n := ∞)).continuous_iteratedFDeriv (m := degree) (by simp)).continuousOn
    choose outerBound outerLe using placedBound
    choose idCap idLe using idBound
    obtain ⟨outer, _, allOuter⟩ := finite_cap outerBound order
    obtain ⟨innerCap, oneLe, allInner⟩ := finite_cap (fun degree => max (idCap degree) (cap degree)) order
    refine ⟨order.factorial * outer * innerCap ^ order, ?_⟩
    filter_upwards [controlled] with index control
    intro base inside
    have dom := (boxMap control).mono_right contained
    have imageMem := boxMap control inside
    have preimageReg := profileSmooth control
    have composed := norm_iteratedFDerivWithin_comp_le (n := order) regular preimageReg (by simp)
      opened.uniqueDiffOn isOpen_ball.uniqueDiffOn dom inside (C := outer) (D := innerCap)
    rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (s := disk) order isOpen_ball inside]
    apply composed
    · intro degree leOrder
      rw [iteratedFDerivWithin_of_isOpen degree opened (contained imageMem)]
      exact (outerLe degree _ imageMem).trans (allOuter degree leOrder)
    · intro degree pos leOrder
      rw [iteratedFDerivWithin_of_isOpen degree isOpen_ball inside]
      change ‖iteratedFDeriv ℝ degree (fun pos => (id pos, height index pos)) base‖ ≤ _
      rw [iteratedFDeriv_prodMk (contDiffAt_id (n := ∞))
        ((smoothed control).contDiffAt (isOpen_ball.mem_nhds inside)) (by simp), ContinuousMultilinearMap.opNorm_prod]
      exact ((max_le_max (idLe degree _ (ball_subset_closedBall inside))
        ((capBounds degree _ _ _ control).2 base inside)).trans (allInner degree leOrder)).trans
          (le_self_pow₀ oneLe (by omega))

end Cartan.GateSheetChartEstimates
