import Cartan.Lib.FoldedSharpContinuation
import Cartan.Lib.FoldedLabelReflection
import Cartan.Lib.FoldedOrbitGapReflection

noncomputable section

namespace Cartan.FoldedEndpointSignedGraph

open Folded SharpContinuation

theorem selector_even (data : MovingData) (rows : BandRows) (time label : ℝ) :
    sectionBeta (roundSection data rows) time (-label) = sectionBeta (roundSection data rows) time label := by
  simp only [sectionBeta, FoldedLabelReflection.round_neg, FoldedLabelReflection.mirror, Matrix.cons_val,
    WithLp.ofLp_toLp]

theorem slice_reflect (data : MovingData) (rows : BandRows) (time label : ℝ) :
    sectionSlice (roundSection data rows) time (-label) =
      FoldedOrbitGapReflection.mirror (sectionSlice (roundSection data rows) time label) := by
  unfold sectionSlice
  rw [selector_even, FoldedLabelReflection.round_neg]
  let source := roundSection data rows (sectionBeta (roundSection data rows) time label) label
  let triple : Vec 3 := !₂[source 0, source 1, source 3]
  change direction (FoldedOrbitGapReflection.mirror triple) = FoldedOrbitGapReflection.mirror (direction triple)
  rw [direction, FoldedOrbitGapReflection.mirror_norm, direction, map_smul]

private theorem mirror_derivative (curve : ℝ → Vec 3)
    (parity : ∀ label, curve (-label) = FoldedOrbitGapReflection.mirror (curve label)) (label : ℝ) :
    deriv curve (-label) = -FoldedOrbitGapReflection.mirror (deriv curve label) := by
  let mirror := FoldedOrbitGapReflection.mirror
  have reflected : (fun arg => curve (-arg)) = mirror ∘ curve := funext parity
  by_cases diff : DifferentiableAt ℝ curve label
  · have tangent := (mirror.hasFDerivAt.comp_hasDerivAt label diff.hasDerivAt).deriv
    rw [← reflected, deriv_comp_neg] at tangent
    exact neg_eq_iff_eq_neg.mp tangent
  · have other : ¬ DifferentiableAt ℝ curve (-label) := by
      intro atNeg
      have back : DifferentiableAt ℝ (fun arg => curve (-arg)) label := atNeg.comp label differentiableAt_id.neg
      have twice : (mirror ∘ (fun arg => curve (-arg))) = curve :=
        funext fun arg => by simpa only [Function.comp_apply, neg_neg] using (parity (-arg)).symm
      exact diff (twice ▸ (mirror.differentiableAt.comp label back))
    rw [deriv_zero_of_not_differentiableAt diff, deriv_zero_of_not_differentiableAt other, map_zero, neg_zero]

theorem parallel_reflect (data : MovingData) (rows : BandRows) (time label height : ℝ) :
    let points := sectionSlice (roundSection data rows)
    parallelSlice points time (-label) (-height) = FoldedOrbitGapReflection.mirror (parallelSlice points time label height) := by
  let points := sectionSlice (roundSection data rows)
  have tangent := mirror_derivative (points time) (slice_reflect data rows time) label
  have point : points time (-label) = FoldedOrbitGapReflection.mirror (points time label) := slice_reflect data rows time label
  have normal : sliceNormal points time (-label) = -FoldedOrbitGapReflection.mirror (sliceNormal points time label) := by
    change direction (crossVec (points time (-label)) (deriv (points time) (-label))) =
      -FoldedOrbitGapReflection.mirror (direction (crossVec (points time label) (deriv (points time) label)))
    rw [show points time (-label) = _ from point, tangent, FoldedOrbitGapReflection.cross_mirror]
    simp [direction, FoldedOrbitGapReflection.mirror_norm]
  change parallelSlice points time (-label) (-height) = _
  simp only [parallelSlice, Real.cos_neg, Real.sin_neg, normal, neg_smul, smul_neg, neg_neg, map_add, map_smul]
  rw [show points time (-label) = _ from point]

theorem graph_reflect (data : MovingData) (rows : BandRows) (param : ℝ) {height : Field ℝ}
    (odd : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (beta label : ℝ) (hl : label ∈ labels) :
    let graph := physicalAngularGraph param (roundSection data rows) height
    graph beta (-label) = FoldedLabelReflection.mirror (graph beta label) := by
  dsimp only [physicalAngularGraph]
  rw [FoldedLabelReflection.round_neg, FoldedLabelReflection.dilated_neg]
  simp only [show ∀ point, FoldedLabelReflection.mirror point 2 = point 2 from fun _ => rfl,
    odd _ _ hl, parallel_reflect]
  have reflected (point : Vec 3) : FoldedOrbitGapReflection.mirror point = !₂[point 0, -point 1, -point 2] := rfl
  rw [reflected]
  ext index
  fin_cases index <;> simp [FoldedLabelReflection.mirror]

end Cartan.FoldedEndpointSignedGraph
