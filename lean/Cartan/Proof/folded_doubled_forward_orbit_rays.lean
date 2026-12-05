import Cartan.Spec.folded_doubled_forward_orbit_rays
import Cartan.Lib.DoubledRaySignedCoefficients
import Cartan.Lib.DoubledRayMatrixEvaluation
import Cartan.Lib.FoldedInteriorAngularChart

noncomputable section

namespace Cartan.Proof

set_option maxHeartbeats 2000000

open Folded FoldedDoubledRayAtlas FoldedSharpLevelCoordinates DoubledRaySignedCoefficients DoubledRayMatrixEvaluation

private theorem meridian_at_clock (sectionMap : Field (Vec 4)) {param signed logq : ℝ}
    (positive : 0 < param) (clock : |signed| = AngularCylinder.stripTime param (Real.exp logq))
    (label amp : ℝ) :
    Real.cos amp • points sectionMap param signed label + Real.sin amp • sliceNormal (points sectionMap param) signed label =
      parallelSlice (sectionSlice sectionMap) logq label amp := by
  have reparam := FoldedSignedParallelCoordinates.parallel_at_reparam
    (FoldedCenterPreparation.sliceAtSquare sectionMap) (timeSquare param) signed
  have same := congrArg (parallelSlice (FoldedCenterPreparation.sliceAtSquare sectionMap)) (timeSquare_log positive clock)
  have equal := reparam.trans (same.trans (FoldedInteriorAngularChart.parallel_at_logSquare sectionMap logq).symm)
  have pointsFn : points sectionMap param = fun arg => FoldedCenterPreparation.sliceAtSquare sectionMap
      (timeSquare param arg) := rfl
  simpa only [parallelSlice, pointsFn] using congrFun (congrFun equal label) amp

theorem folded_doubled_forward_orbit_rays : Cartan.Spec.folded_doubled_forward_orbit_rays := by
  intro data param positive tube rows cap
  dsimp only
  intro buffer
  let sectionMap := roundSection data rows
  obtain ⟨center, normal, cs, ns, placed⟩ := exists_coefficients tube rows cap buffer
  let ray := evaluate center normal
  refine ⟨symmetrize ray, symmetrize_smooth (evaluate_smooth cs ns), symmetrize_even ray, ?_⟩
  intro logq label _ rotation time clock amp _
  have agrees (signed : ℝ) (hs : |signed| = AngularCylinder.stripTime param (Real.exp logq)) :
      ray (signed, sourceDirection rotation label, amp) = orbitRay sectionMap rotation logq label amp := by
    have chamber := meridian_at_clock sectionMap positive hs label amp
    rw [← (placed signed label).1, ← (placed signed label).2] at chamber
    exact (evaluate_at center normal signed label amp rotation).trans
      ((congrArg (BindingLevelRayDifferential.meridianEmbedding rotation) chamber).trans
        (BindingLevelRayDifferential.orbit_eq sectionMap rotation logq label amp).symm)
  exact symmetrize_value (agrees time clock) (agrees (-time) (by simpa only [abs_neg] using clock))

end Cartan.Proof
