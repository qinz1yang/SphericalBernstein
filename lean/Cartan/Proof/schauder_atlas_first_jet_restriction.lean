import Cartan.Spec.schauder_atlas_first_jet_restriction
import Cartan.Lib.LocalHolderJetCalculus
import Cartan.Glue.divergence_first_jet_interior_estimates

namespace Cartan.Proof

open EllipticRegularity PhysicalSchauderAtlas

private theorem firstJetDifferenceNorm {Base Target : Type*} [NormedAddCommGroup Base]
    [NormedSpace ℝ Base] [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (value : Base → Target) (left right : Base) :
    ‖iteratedFDeriv ℝ 1 value left - iteratedFDeriv ℝ 1 value right‖ =
      ‖fderiv ℝ value left - fderiv ℝ value right‖ := by
  have identify (point : Base) : iteratedFDeriv ℝ 1 value point =
      (continuousMultilinearCurryFin1 ℝ Base Target).symm (fderiv ℝ value point) := by
    apply ContinuousMultilinearMap.ext
    intro vectors
    rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]
  rw [identify, identify, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem firstJetCompDifference {dim amb : ℕ} (outerLeft outerRight : Vec amb →L[ℝ] ℝ)
    (innerLeft innerRight : Vec dim →L[ℝ] Vec amb) :
    ‖outerLeft.comp innerLeft - outerRight.comp innerRight‖ ≤
      ‖outerLeft - outerRight‖ * ‖innerLeft‖ + ‖outerRight‖ * ‖innerLeft - innerRight‖ := by
  have split : outerLeft.comp innerLeft - outerRight.comp innerRight =
      (outerLeft - outerRight).comp innerLeft + outerRight.comp (innerLeft - innerRight) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add ((outerLeft - outerRight).opNorm_comp_le _)
    (outerRight.opNorm_comp_le _))

private theorem firstJetPatchRestriction {dim amb : ℕ} {carrier : Set (Vec amb)}
    (patch : Patch dim amb carrier) {exponent bound : ℝ} (positive : 0 < exponent)
    (atMostOne : exponent ≤ 1) (boundNonneg : 0 ≤ bound) :
    ∃ cap : ℝ, 0 ≤ cap ∧ ∀ (height first : Vec amb → ℝ), Set.EqOn first height carrier →
      HolderJetBound Set.univ 1 exponent bound first →
      HolderJetBound (ball dim 2) 1 exponent cap (height ∘ patch.chart) := by
  let closed := Metric.closedBall (0 : Vec dim) 2
  have inner : ball dim 2 ⊆ closed := Metric.ball_subset_closedBall
  have outer : closed ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  have compact : IsCompact closed := isCompact_closedBall _ _
  have chartRegular : ContDiffOn ℝ 1 patch.chart closed :=
    (patch.regular.of_le (by norm_num)).mono outer
  obtain ⟨lip, chartLip⟩ := chartRegular.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) compact
  have chartSlope (point : Vec dim) (member : point ∈ ball dim 2) :
      ‖fderiv ℝ patch.chart point‖ ≤ (lip : ℝ) :=
    norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds member) (chartLip.mono inner)
  obtain ⟨variation, chartVariation⟩ := (DivergenceJets.localHolder_of_succ (order := 1)
    Metric.isOpen_ball positive atMostOne (patch.regular.of_le (by norm_num))).2 closed compact outer
  let slopeCap := bound * (lip : ℝ)
  let holderCap := bound * (lip : ℝ) ^ exponent * (lip : ℝ) + bound * variation
  let cap := max bound (max slopeCap holderCap)
  have capValue : bound ≤ cap := le_max_left ..
  have capSlope : slopeCap ≤ cap := (le_max_left ..).trans (le_max_right ..)
  have capHolder : holderCap ≤ cap := (le_max_right ..).trans (le_max_right ..)
  refine ⟨cap, boundNonneg.trans capValue, ?_⟩
  intro height first same jet
  obtain ⟨region, _, imageEq⟩ := patch.image
  have traceEq : Set.EqOn (height ∘ patch.chart) (first ∘ patch.chart) (ball dim 2) := by
    intro point member
    have imageMem : patch.chart point ∈ patch.chart '' ball dim 3 :=
      ⟨point, outer (inner member), rfl⟩
    rw [imageEq] at imageMem
    exact (same imageMem.1).symm
  have firstRegular : ContDiff ℝ 1 first := contDiffOn_univ.mp jet.regular
  have chain (point : Vec dim) (member : point ∈ ball dim 2) :
      fderiv ℝ (height ∘ patch.chart) point =
        (fderiv ℝ first (patch.chart point)).comp (fderiv ℝ patch.chart point) := by
    have firstDiff := firstRegular.differentiable one_ne_zero (patch.chart point)
    have chartDiff := (chartRegular.contDiffAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds member) inner)).differentiableAt one_ne_zero
    exact ((firstDiff.hasFDerivAt.comp point chartDiff.hasFDerivAt).congr_of_eventuallyEq
      (traceEq.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds member))).fderiv
  have firstSlope (point : Vec amb) : ‖fderiv ℝ first point‖ ≤ bound := by
    simpa only [norm_iteratedFDeriv_one] using jet.bounded 1 le_rfl point (Set.mem_univ _)
  refine ⟨(jet.regular.comp (chartRegular.mono inner) (Set.mapsTo_univ ..)).congr
    (fun _ member => traceEq member), ?_, ?_⟩
  · intro order orderLe point member
    interval_cases order
    · rw [norm_iteratedFDeriv_zero, traceEq member]
      exact (by simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using
        jet.bounded 0 (by decide) (patch.chart point) (Set.mem_univ _) :
          ‖(first ∘ patch.chart) point‖ ≤ bound).trans capValue
    · rw [norm_iteratedFDeriv_one, chain point member]
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (firstSlope _) (chartSlope point member) (norm_nonneg _) boundNonneg)).trans capSlope
  · intro left leftMem right rightMem
    have chartDistance : ‖patch.chart left - patch.chart right‖ ≤ (lip : ℝ) * ‖left - right‖ := by
      simpa only [dist_eq_norm] using chartLip.dist_le_mul left (inner leftMem) right (inner rightMem)
    have distancePower := Real.rpow_le_rpow (norm_nonneg _) chartDistance positive.le
    rw [Real.mul_rpow lip.coe_nonneg (norm_nonneg _)] at distancePower
    have outerChange := jet.holder (patch.chart left) (Set.mem_univ _) (patch.chart right) (Set.mem_univ _)
    rw [firstJetDifferenceNorm] at outerChange
    have scaled := outerChange.trans (mul_le_mul_of_nonneg_left distancePower boundNonneg)
    have innerChange := chartVariation left (inner leftMem) right (inner rightMem)
    rw [firstJetDifferenceNorm] at innerChange
    rw [firstJetDifferenceNorm, chain left leftMem, chain right rightMem]
    calc
      _ ≤ _ := firstJetCompDifference _ _ _ _
      _ ≤ (bound * ((lip : ℝ) ^ exponent * ‖left - right‖ ^ exponent)) * (lip : ℝ) +
          bound * (variation * ‖left - right‖ ^ exponent) :=
        add_le_add (mul_le_mul scaled (chartSlope left leftMem) (norm_nonneg _) (by positivity))
          (mul_le_mul (firstSlope _) innerChange (norm_nonneg _) boundNonneg)
      _ = holderCap * ‖left - right‖ ^ exponent := by dsimp [holderCap]; ring
      _ ≤ cap * ‖left - right‖ ^ exponent :=
        mul_le_mul_of_nonneg_right capHolder (Real.rpow_nonneg (norm_nonneg _) _)

theorem schauder_atlas_first_jet_restriction : Cartan.Spec.schauder_atlas_first_jet_restriction := by
  classical
  intro dim amb carrier atlas exponent bound positive atMostOne boundNonneg
  choose cap nonneg restrict using fun index : Fin atlas.count =>
    firstJetPatchRestriction (atlas.patch index) positive atMostOne boundNonneg
  refine ⟨∑ index, cap index, Finset.sum_nonneg (fun index _ => nonneg index), ?_⟩
  intro height first same jet index
  exact Cartan.Glue.divergence_first_jet_holder_mono (restrict index height first same jet)
    (Finset.single_le_sum (fun other _ => nonneg other) (Finset.mem_univ index))

end Cartan.Proof
