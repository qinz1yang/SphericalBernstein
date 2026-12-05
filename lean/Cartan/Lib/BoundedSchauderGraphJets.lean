import Cartan.Lib.PhysicalSchauderLinearJets
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open Set InnerProductSpace

namespace Cartan.BoundedSchauderGraphJets

open DivergenceJets (firstJet)
open PhysicalSchauderLinearJets (heightCap compactJets)
open PhysicalSchauderAtlas (ball)
open EllipticRegularity (HolderJetBound)

theorem graphJetControl {dim : ℕ} {exponent chartBound : ℝ}
    (positive : 0 < exponent) (atMostOne : exponent ≤ 1) (nonneg : 0 ≤ chartBound)
    (time : Icc (0 : ℝ) 1) (graph : Vec dim → ℝ)
    (height : ∀ point ∈ ball dim 2, |graph point| ≤ heightCap)
    (jets : HolderJetBound (ball dim 2) 1 exponent chartBound graph) :
    let sectionJet := fun point => ((time : ℝ), firstJet graph point)
    MapsTo sectionJet (ball dim 2) (Icc (0 : ℝ) 1 ×ˢ compactJets dim chartBound) ∧
      ContinuousOn sectionJet (ball dim 2) ∧ ∀ left ∈ ball dim 2, ∀ right ∈ ball dim 2,
        ‖sectionJet left - sectionJet right‖ ≤ 4 * (1 + chartBound) * ‖left - right‖ ^ exponent := by
  have derivativeBound (point) (inside : point ∈ ball dim 2) : ‖fderiv ℝ graph point‖ ≤ chartBound := by
    simpa using jets.bounded 1 le_rfl point inside
  have slopeBound (point) (inside : point ∈ ball dim 2) : ‖gradient graph point‖ ≤ chartBound := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using derivativeBound point inside
  have slopeContinuous : ContinuousOn (gradient graph) (ball dim 2) :=
    (toDual ℝ (Vec dim)).symm.continuous.comp_continuousOn
      (jets.regular.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  refine ⟨fun point inside => ⟨time.property, Metric.ball_subset_closedBall inside,
    abs_le.mp (height point inside), ?_⟩,
    continuousOn_const.prodMk (continuous_id.continuousOn.prodMk (jets.regular.continuousOn.prodMk slopeContinuous)), ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, firstJet] using slopeBound point inside
  intro left leftMem right rightMem
  have powerNonneg := Real.rpow_nonneg (norm_nonneg (left - right)) exponent
  have base : ‖left - right‖ ≤ 4 * ‖left - right‖ ^ exponent := by
    by_cases small : ‖left - right‖ ≤ 1
    · linarith [Real.self_le_rpow_of_le_one (norm_nonneg (left - right)) small atMostOne]
    · have leftNorm : ‖left‖ < 2 := by simpa [ball, Metric.mem_ball] using leftMem
      have rightNorm : ‖right‖ < 2 := by simpa [ball, Metric.mem_ball] using rightMem
      linarith [norm_sub_le left right, Real.one_le_rpow (le_of_not_ge small) positive.le]
  have heightDiff : ‖graph left - graph right‖ ≤ chartBound * ‖left - right‖ :=
    (convex_ball (0 : Vec dim) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun point inside => (jets.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).differentiableAt (by decide))
      derivativeBound rightMem leftMem
  have oneJet (point : Vec dim) : iteratedFDeriv ℝ 1 graph point =
      (continuousMultilinearCurryFin1 ℝ (Vec dim) ℝ).symm (fderiv ℝ graph point) := by
    ext args
    simp
  have slopeDiff : ‖gradient graph left - gradient graph right‖ ≤ chartBound * ‖left - right‖ ^ exponent := by
    have estimate := jets.holder left leftMem right rightMem
    rw [oneJet, oneJet, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at estimate
    simpa only [gradient, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using estimate
  change max ‖(time : ℝ) - time‖ (max ‖left - right‖
    (max ‖graph left - graph right‖ ‖gradient graph left - gradient graph right‖)) ≤ _
  rw [sub_self, norm_zero]
  refine max_le (by positivity) (max_le (base.trans ?_) (max_le (heightDiff.trans ?_) (slopeDiff.trans ?_)))
  · exact mul_le_mul_of_nonneg_right (by linarith) powerNonneg
  · calc
      _ ≤ chartBound * (4 * ‖left - right‖ ^ exponent) := mul_le_mul_of_nonneg_left base nonneg
      _ = (chartBound * 4) * ‖left - right‖ ^ exponent := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) powerNonneg
  · exact mul_le_mul_of_nonneg_right (by linarith) powerNonneg

theorem holderJetBoundZero {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {domain : Set (Vec dim)} {field : Vec dim → Target} {exponent bound : ℝ}
    (regular : ContinuousOn field domain) (cap : ∀ point ∈ domain, ‖field point‖ ≤ bound)
    (variation : ∀ left ∈ domain, ∀ right ∈ domain, ‖field left - field right‖ ≤ bound * ‖left - right‖ ^ exponent) :
    HolderJetBound domain 0 exponent bound field := by
  refine ⟨contDiffOn_zero.mpr regular, ?_, ?_⟩
  · intro order orderLe point inside
    have orderZero : order = 0 := Nat.eq_zero_of_le_zero orderLe
    subst order
    rw [norm_iteratedFDeriv_zero]
    exact cap point inside
  · intro left leftMem right rightMem
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map] using variation left leftMem right rightMem

end Cartan.BoundedSchauderGraphJets
