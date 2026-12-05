import Cartan.Lib.FoldedSignedTraceMeridianEntries
import Cartan.Lib.FoldedSignedTraceOrbitEntry
import Cartan.Lib.FoldedSignedTraceIncrementAlgebra
import Cartan.Lib.AngularCylinderAdaptedTrace

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedSignedParallelTraceValue

open AngularCylinder Folded FoldedCenterPreparation FoldedCoreSlab FoldedChamberHessianFiber
open FoldedSharpLevelCoordinates PresentedSlabRayFrame SlabPresentedMeridianEntries
open SlabPresentedOrbitEntries CoreSlabMeridianRates FoldedSignedTraceRayGradient

set_option maxHeartbeats 1700000 in
theorem at_offset {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param sheet time label angle : ℝ} (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (hs : IsSheet sheet) (buffer : SectionBuffer sectionMap) (frames : ∀ logq arg, arg ∈ FoldedSignedTraceRegularFrame.interior →
      FoldedContactGram.Frame (sectionSlice sectionMap) param logq arg)
    (valid : label ∈ FoldedSignedTraceRegularFrame.interior) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation) :
    let points := sectionSlice sectionMap
    let sl := measureSlice points param time label
    parallelTrace (radialDrift param) graph.distance (signedSite points param sheet time label angle rot) =
      SlabRayIncrementAlgebra.value points param time label angle
        (speedTime points param time label / (1 + sl.speed ^ 2) + radialDrift param (sheet * timeAt param time) * (sheet * sl.speed)) := by
  let points := sectionSlice sectionMap
  let pos := signedSite points param sheet time label angle rot
  let normal := unitRay points time label angle rot
  let principal := axes points time label rot
  let sl := measureSlice points param time label
  let square := 1 + sl.speed ^ 2
  let slide := slideAt points param time label angle
  let stretch := stretchAt points param time label angle
  let gradZ := (dataAt points param time label).gradient
  let differential := fderiv ℝ (grad graph.distance) pos
  let fraction := fun idx => (Real.sin angle + sl.curv idx * Real.cos angle) / stretch idx
  have frame := frames time label valid
  have inside : label ∈ SharpContinuation.labels := Ioo_subset_Icc_self valid
  have band : |angle| ≤ 1/2^18 := small.le.trans (by norm_num)
  have st := FoldedSignedTraceRegularFrame.stretch_ne buffer frame valid band
  have facts := ray_facts pres positive hs time inside small rot
  obtain ⟨nn,pn,tp,tn,_⟩ := placed_frame frame angle rot
  have pp : ⟪pos.2,pos.2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,show ‖pos.2‖ = 1 from facts.2.1,one_pow]
  have axesPos : ∀ idx, ⟪principal idx,pos.2⟫_ℝ = 0 := Fin.cases tp (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have axesNor : ∀ idx, ⟪principal idx,normal⟫_ℝ = 0 := Fin.cases tn (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have trace := parallelTrace_adapted (dim := 4) graph.distance pos (radialDrift param) (sheet * sl.speed) normal principal
    (signed_gradient pres positive hs frame inside small rot) pp nn pn axesPos axesNor (axes_orthonormal frame rot)
  have merid := FoldedSignedTraceMeridianEntries.entries pres positive hs frames valid small rot (st 0)
  have diag : ∀ idx, pairing (differential (0,principal idx)) (0,principal idx) = -fraction idx := by
    refine Fin.cases ?_ (fun pole => ?_)
    · dsimp only [principal,axes,Fin.cons_zero,fraction]
      rw [← neg_div]; exact merid.1
    · dsimp only [principal,axes,Fin.cons_succ,fraction]
      have foot : 0 < sliceGap (points time label) pole := by
        simpa [parallelSlice,points] using FoldedSignedTraceRegularFrame.gap_positive buffer time valid (angle := 0) (by norm_num) pole
      rw [← neg_div]
      exact FoldedSignedTraceOrbitEntry.entry pres positive hs frame inside small rot pole foot.ne'
        (FoldedSignedTraceRegularFrame.gap_positive buffer time valid band pole).ne' (st pole.succ)
  have square_eq : 1 + (sheet * sl.speed)^2 = square := by
    rcases hs with he | he <;> simp [he,square]
  change parallelTrace (radialDrift param) graph.distance pos = _
  rw [trace,merid.2,square_eq]
  change -( (-speedTime points param time label + slide * gradZ / stretch 0) / square +
    ∑ idx : Fin 4, pairing (differential (0,principal idx)) (0,principal idx)) +
    radialDrift param (sheet * timeAt param time) * (sheet * sl.speed) = _
  simp_rw [diag]
  rw [Finset.sum_neg_distrib]
  change _ = speedTime points param time label / square + radialDrift param (sheet * timeAt param time) * (sheet * sl.speed) -
    slide * gradZ / (stretch 0 * square) + ∑ idx, fraction idx
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem increment {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param logq time label angle : ℝ} (pres : Presentation param sectionMap height graph) (positive : 0 < param)
    (buffer : SectionBuffer sectionMap) (frames : ∀ xx arg, arg ∈ FoldedSignedTraceRegularFrame.interior →
      FoldedContactGram.Frame (sectionSlice sectionMap) param xx arg)
    (valid : label ∈ FoldedSignedTraceRegularFrame.interior) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (clock : |time| = stripTime param (Real.exp logq)) :
    let ray := fun offset => (time,orbitRay sectionMap rot logq label offset)
    let trace := parallelTrace (radialDrift param) graph.distance
    trace (ray angle) = trace (ray 0) + angle * tubeLevel (sectionSlice sectionMap) param ![logq,label,angle,0,0,0] := by
  obtain ⟨sheet,hs,clockEq⟩ : ∃ sheet, IsSheet sheet ∧ time = sheet * timeAt param logq := by
    by_cases pos : 0 ≤ time
    · exact ⟨1,Or.inl rfl,by simpa [abs_of_nonneg pos,timeAt] using clock⟩
    · refine ⟨-1,Or.inr rfl,?_⟩
      simpa [abs_of_neg (lt_of_not_ge pos),timeAt] using congrArg Neg.neg clock
  subst time
  let points := sectionSlice sectionMap
  change parallelTrace (radialDrift param) graph.distance (signedSite points param sheet logq label angle rot) =
    parallelTrace (radialDrift param) graph.distance (signedSite points param sheet logq label 0 rot) + _
  rw [at_offset pres positive hs buffer frames valid small rot,
    at_offset pres positive hs buffer frames valid (angle := 0) (by norm_num) rot]
  apply FoldedSignedTraceIncrementAlgebra.of_stretches
  · exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp (small.trans (by linarith [Real.pi_gt_three] : (1/2^22:ℝ) < Real.pi/2)))).ne'
  · exact FoldedSignedTraceRegularFrame.stretch_ne buffer (frames logq label valid) valid (small.le.trans (by norm_num))

end Cartan.FoldedSignedParallelTraceValue
