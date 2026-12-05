import Cartan.Spec.schauder_finite_compact_jet_estimates
import Cartan.Lib.CompactSchauderFieldBounds
import Cartan.Lib.BoundedSchauderGraphJets

noncomputable section

open Set Metric

namespace Cartan.Proof

open CompactSchauderFieldBounds BoundedSchauderGraphJets
open DivergenceJets (Jet firstJet)
open PhysicalSchauderLinearJets (heightCap)
open EllipticRegularity (HolderJetBound)

theorem schauder_finite_compact_jet_estimates : Cartan.Spec.schauder_finite_compact_jet_estimates := by
  intro dim count exponent chartBound positive atMostOne nonneg coef data domain region regular elliptic
  have compact : IsCompact region := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _)))
  have convex : Convex ℝ region := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
    ((convex_Icc _ _).prod (convex_closedBall _ _)))
  obtain ⟨lower, upper, lowerPos, ordered, quadratic⟩ := finiteCompactEllipticity compact coef
    (fun index => (regular index).1.continuousOn) (fun index point inside => (elliptic index point inside).2)
  obtain ⟨coefCap, coefNonneg, coefBound, coefLip⟩ :=
    compactFamilyLipschitz compact convex coef (fun index => (regular index).1)
  obtain ⟨dataCap, dataNonneg, dataBound, dataLip⟩ :=
    compactFamilyLipschitz compact convex data (fun index => (regular index).2)
  let cap := max coefCap dataCap
  let factor := 4 * (1 + chartBound)
  let bound := max heightCap (max cap (cap * factor))
  have heightLe : heightCap ≤ bound := le_max_left ..
  have capLe : cap ≤ bound := (le_max_left ..).trans (le_max_right ..)
  have productLe : cap * factor ≤ bound := (le_max_right ..).trans (le_max_right ..)
  have factorNonneg : 0 ≤ factor := by dsimp [factor]; positivity
  refine ⟨lower, upper, bound, lowerPos, ordered, (by norm_num [heightCap] : 0 ≤ heightCap).trans heightLe, ?_⟩
  intro index time graph height jets
  obtain ⟨jetMem, jetContinuous, jetVariation⟩ := graphJetControl positive atMostOne nonneg time graph height jets
  refine ⟨fun _ inside => jetMem inside, fun point inside => (height point inside).trans heightLe,
    fun _ inside => (elliptic index _ (jetMem inside)).1, fun _ inside => quadratic index _ (jetMem inside), ?_⟩
  have composeField {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
      (field : ℝ × Jet dim → Target) (size : ℝ) (sizeNonneg : 0 ≤ size) (sizeLe : size ≤ cap)
      (fieldContinuous : ContinuousOn field region) (fieldBound : ∀ point ∈ region, ‖field point‖ ≤ size)
      (fieldDiff : ∀ left ∈ region, ∀ right ∈ region, ‖field left - field right‖ ≤ size * ‖left - right‖) :
      HolderJetBound domain 0 exponent bound (fun point => field ((time : ℝ), firstJet graph point)) := by
    apply holderJetBoundZero (fieldContinuous.comp jetContinuous jetMem)
    · exact fun point inside => (fieldBound _ (jetMem inside)).trans (sizeLe.trans capLe)
    · intro left leftMem right rightMem
      calc
        _ ≤ _ := fieldDiff _ (jetMem leftMem) _ (jetMem rightMem)
        _ ≤ size * (factor * ‖left - right‖ ^ exponent) :=
          mul_le_mul_of_nonneg_left (jetVariation left leftMem right rightMem) sizeNonneg
        _ = (size * factor) * ‖left - right‖ ^ exponent := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right sizeLe factorNonneg).trans productLe)
          (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨composeField (coef index) coefCap coefNonneg (le_max_left ..) (regular index).1.continuousOn
      (coefBound index) (coefLip index),
    composeField (data index) dataCap dataNonneg (le_max_right ..) (regular index).2.continuousOn
      (dataBound index) (dataLip index)⟩

end Cartan.Proof
