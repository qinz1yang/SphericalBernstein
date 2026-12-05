import Cartan.Spec.folded_square_parallel_perturbation
import Cartan.Spec.folded_square_parallel_exact_caps
import Cartan.Spec.folded_square_interior_root_brackets
import Cartan.Spec.folded_square_source_section_jets
import Cartan.Spec.folded_square_implicit_label_jets
import Cartan.Spec.folded_square_parallel_jet_transfer
import Cartan.Spec.folded_square_wall_parallel_vanishing

namespace Cartan.Glue

open Set Folded FoldedSquareTube FoldedCenterPreparation FoldedSquareParallelJets

private theorem relaxJet {reference points : Field (Vec 3)} {square small large : ℝ} {pair : ℝ × ℝ}
    (jet : StripJetAt reference points square pair small) (bound : small ≤ large) :
    StripJetAt reference points square pair large :=
  ⟨le_trans jet.value bound, jet.labelDiff, jet.errorDiff, le_trans jet.errorBound bound⟩

private theorem perturbationOfJets (reference points : Field (Vec 3)) (tolerance : ℝ)
    (jets : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle,
      StripJetAt reference points square pair tolerance)
    (walls : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle, ∀ index : Fin 3,
      sourceGap pair.1 index = 0 → sliceGap (strip points square pair) index =
        sliceGap (strip reference square pair) index) : StripPerturbation reference points tolerance := by
  refine ⟨fun square hs pair hp => (jets square hs pair hp).value, ?_,
    fun square hs pair hp => (jets square hs pair hp).labelDiff, walls⟩
  intro square hs first hfirst second hsecond
  have convexRect : Convex ℝ rectangle := (convex_Icc (𝕜 := ℝ) _ _).prod (convex_Icc _ _)
  simpa only [dist_eq_norm] using convexRect.norm_image_sub_le_of_norm_fderiv_le
    (f := stripError reference points square) (fun pair hp => (jets square hs pair hp).errorDiff)
    (fun pair hp => (jets square hs pair hp).errorBound) hsecond hfirst

theorem folded_square_parallel_perturbation :
    Cartan.Spec.folded_square_parallel_exact_caps →
    Cartan.Spec.folded_square_interior_root_brackets →
    Cartan.Spec.folded_square_source_section_jets →
    Cartan.Spec.folded_square_implicit_label_jets →
    Cartan.Spec.folded_square_parallel_jet_transfer →
    Cartan.Spec.folded_square_wall_parallel_vanishing →
    Cartan.Spec.folded_square_parallel_perturbation := by
  intro caps brackets sourceJets inverseJets parallels wall data param buffered
  dsimp only
  intro descent chart tolerance positive
  let original := fittedRows data param
  let reference := roundSection data original
  let fitted := fittedPoints data param
  obtain ⟨low, high, lowPos, ordered, highLt, ends⟩ := caps data param buffered descent chart
  obtain ⟨left, right, leftPos, orderedRadii, rightLt, regular, refRoots, rowRoots⟩ :=
    brackets data param buffered descent low high lowPos ordered highLt
  obtain ⟨joint, chooseSource⟩ := inverseJets reference low high left right lowPos ordered highLt
    leftPos orderedRadii rightLt regular refRoots
  have immersed : ∀ square ∈ Icc low high, ∀ label ∈ labels,
      ‖fitted square label‖ = 1 ∧ deriv (fitted square) label ≠ 0 := by
    intro square hs label hl
    have inside : square ∈ Ico (0 : ℝ) 1 := ⟨lowPos.le.trans hs.1, hs.2.trans_lt highLt⟩
    exact ⟨(chart.signed square inside).norm_eq_one label hl, chart.immersed square inside label hl⟩
  obtain ⟨centerTol, centerPos, toParallel⟩ := parallels fitted low high joint immersed tolerance positive
  obtain ⟨sourceTol, sourcePos, toCenter⟩ := chooseSource centerTol centerPos
  obtain ⟨bound, boundPos, toSource⟩ := sourceJets data param buffered left right leftPos
    orderedRadii rightLt sourceTol sourcePos
  refine ⟨bound, boundPos, ?_⟩
  intro rows capRows close rowDescent
  let actual := roundSection data rows
  let points := sliceAtSquare actual
  change StripPerturbation fitted points tolerance
  have centers := toCenter actual (rowRoots rows capRows rowDescent) (toSource rows capRows close)
  have middle := toParallel points centers
  have cover : ∀ square ∈ Ico (0 : ℝ) 1, ∀ pair ∈ rectangle,
      StripJetAt fitted points square pair tolerance := by
    intro square hs pair hp
    by_cases interior : square ∈ Icc low high
    · exact middle square interior pair hp
    · exact relaxJet (reference := fitted) (points := points)
        (ends rows capRows rowDescent square hs interior pair hp) positive.le
  apply perturbationOfJets fitted points tolerance cover
  intro square _ pair hp index vanishes
  exact (wall data rows square pair hp index vanishes).trans
    (wall data original square pair hp index vanishes).symm

end Cartan.Glue
