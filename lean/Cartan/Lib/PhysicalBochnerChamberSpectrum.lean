import Cartan.Lib.PhysicalBochnerPrincipalData
import Cartan.Lib.PhysicalBochnerOrbitVelocities
import Cartan.Lib.PhysicalPrincipalRayGram

noncomputable section

open Set Filter Topology Function Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalBochnerChamberSpectrum

open EuclidVar.Analysis.GeometricMeasure.Submanifold Round Folded PhysicalChamberForms
open PhysicalBochnerSurfaceTrace PhysicalBochnerTubeDifferential PhysicalBochnerPrincipalData
open PhysicalDistanceBochnerForms PhysicalSectionRealization PhysicalPrincipalCongruence
open PhysicalChamberJets PhysicalPrincipalOrbitBlocks PhysicalBochnerOrbitVelocities
open FoldedEndpointOrbitTangents FoldedEndpointPrincipalFrame PhysicalDistanceMassForms

theorem chart_velocity {source : Type*} [NormedAddCommGroup source] [NormedSpace ℝ source]
    {amb dim : ℕ} {surface : Set (Vec amb)} (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    {plot : source → Vec amb} {site : source} {rate : source →L[ℝ] Vec amb}
    (smooth : HasFDerivAt plot rate site) (lands : ∀ᶠ arg in 𝓝 site, plot arg ∈ surface) (direction : source) :
    rate direction ∈ tangentSpaceT surface (plot site) := by
  let line := fun time : ℝ => site + time • direction
  have start : line 0 = site := by simp [line]
  have speed : HasDerivAt line direction 0 := by
    simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add site)
  have nearby := speed.continuousAt.tendsto
  rw [start] at nearby
  have tangent := SlabGaugeTangentGeometry.curve_velocity charts
    (smooth.comp_hasDerivAt_of_eq 0 speed start.symm) (nearby.eventually lands)
  simpa only [Function.comp_apply, start] using tangent

private def order (count : ℕ) : Fin (count + 3 + 2) ≃ Fin 2 ⊕ (Fin 3 ⊕ Fin count) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans
    ((Equiv.refl _).sumCongr (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)))

theorem canonical {count : ℕ} {center : PhysicalCenter} {normal : Vec (count + 1 + 6) → Vec (count + 1 + 6)}
    {distance : Vec (count + 1 + 6) → ℝ} (row : count + 1 = 4 ∨ count + 1 = 6)
    (tube : PhysicalSignedTube.SignedTube (count + 1) center normal) (bounds : ChamberBounds (count + 1) center)
    (coord : TubeCoordinate (count + 1) center normal distance) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    HasSpectrum (count + 1) center distance (meridianPoint (axis (0 : Fin (count + 1)))
      (physicalPoint center site.1 site.2)) := by
  classical
  let vector := Round.axis (0 : Fin (count + 1))
  have unit : ‖vector‖ = 1 := by simp [vector, Round.axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let pos := uncurry (physicalPoint center)
  let nor := uncurry (compactNormal (physicalPoint center))
  let geom := geometry (count + 1) center site.1 site.2
  let base := place (pos site)
  let op := fderiv ℝ (gradient distance) base
  let vel := fun slot => derivAxis slot (physicalPoint center) site.1 site.2
  let rates := fun slot => derivAxis slot (compactNormal (physicalPoint center)) site.1 site.2
  have posReg := PhysicalSectionRealization.section_contDiffAt (pair := site) tube inside
  have posD := posReg.differentiableAt (by decide)
  have norD := (PhysicalSectionRayDifferential.section_data (site := site) tube inside).1.differentiableAt (by decide)
  have chartEx : Nonempty (Chart geom.metric geom.secondForm) := by
    apply chart_exists (Matrix.posSemidef_gram (𝕜 := ℝ) _) (nondegenerate (by omega : 0 < count) bounds inside).1
    ext first last
    change inner ℝ (derivAxis last (derivAxis first (physicalPoint center)) site.1 site.2) _ = _
    change _ = inner ℝ (derivAxis first (derivAxis last (physicalPoint center)) site.1 site.2) _
    rw [second_axis_eq posReg, second_axis_eq posReg, (posReg.isSymmSndFDerivAt (by norm_num)).eq]
  obtain ⟨chart⟩ := chartEx
  let principal := Angular.reframe vel chart.basis
  have posRate := place.toContinuousLinearMap.hasFDerivAt.comp site posD.hasFDerivAt
  have norRate := place.toContinuousLinearMap.hasFDerivAt.comp site norD.hasFDerivAt
  have near : ∀ᶠ arg in 𝓝 site, arg ∈ chamber := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  have lands : ∀ᶠ arg in 𝓝 site, place (pos arg) ∈ centerSet (count + 1) center := near.mono fun _ h => placed_mem tube h vector unit
  have agree : gradient distance ∘ place ∘ pos =ᶠ[𝓝 site] place ∘ nor := by
    filter_upwards [near, lands] with arg harg mem
    exact (center_read coord mem).2.trans (tube.sectionNormal _ _ harg vector unit)
  have actual := (((gradient_regular coord.1).differentiable (by decide) base).hasFDerivAt.comp site posRate).congr_of_eventuallyEq agree.symm
  have coordRate (slot : Fin 2) : op (place (vel slot)) = place (rates slot) := by
    have entry := DFunLike.congr_fun (actual.unique norRate) (PhysicalChamberJets.axis slot)
    change op (place (fderiv ℝ pos site _)) = place (fderiv ℝ nor site _) at entry
    simpa only [vel, rates, axis_eq_fderiv posD, axis_eq_fderiv norD] using entry
  have coordMem (slot : Fin 2) : place (vel slot) ∈ tangentSpaceT (centerSet (count + 1) center) base := by
    rw [show vel slot = fderiv ℝ pos site (PhysicalChamberJets.axis slot) from axis_eq_fderiv posD slot]
    exact chart_velocity (center_charts row tube) posRate lands _
  have principalMem (slot : Fin 2) : place (principal slot) ∈ tangentSpaceT (centerSet (count + 1) center) base := by
    simp only [principal, Angular.reframe, Angular.synth, map_sum, map_smul]
    exact Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (coordMem idx)
  have principalRate (slot : Fin 2) : op (place (principal slot)) = -chart.curv slot • place (principal slot) := by
    have entry := PhysicalPrincipalRayGram.principal_normal_rate (PhysicalSectionRayDifferential.rayFrame_at tube inside) chart slot
    change Angular.reframe rates chart.basis slot = -chart.curv slot • principal slot at entry
    calc
      _ = place (Angular.reframe rates chart.basis slot) := by
        simp only [principal, Angular.reframe, Angular.synth, map_sum, map_smul, coordRate]
      _ = _ := by rw [entry, map_smul]
  have merOrth : Orthonormal ℝ principal := Matrix.gram_eq_one_iff_orthonormal.mp
    ((Angular.gram_reframe vel chart.basis).trans chart.metric_eq)
  let family := Sum.elim (fun slot => place (principal slot)) (Sum.elim (rotationTangent (count + 1))
    (fun slot : Fin count => axialVector (Round.axis slot.succ)))
  let frame := family ∘ order count
  have fullOrth : Orthonormal ℝ family := placed_orthonormal merOrth
  obtain ⟨rotEntries, axEntries⟩ := orbit_entries row tube bounds coord inside
  let curv := curvatures count geom chart.curv
  have per (slot : Fin (count + 3 + 2)) : frame slot ∈ tangentSpaceT (centerSet (count + 1) center) base ∧
      op (frame slot) = -curv slot • frame slot := by
    refine Fin.addCases (fun idx => ?_) (fun idx => ?_) slot
    · refine Fin.addCases (fun ax => ?_) (fun rot => ?_) idx
      · simp only [frame, curv, curvatures, Fin.append_left, order, Function.comp_apply,
          Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
          Equiv.sumCongr_apply, Sum.map_inr, family, Sum.elim_inr]
        exact axEntries ax
      · simp [frame, curv, curvatures, order, family]
        simpa only [neg_smul] using (show rotationTangent (count + 1) rot ∈ tangentSpaceT (centerSet (count + 1) center) base ∧
          op (rotationTangent (count + 1) rot) = -geom.gapCurv rot • rotationTangent (count + 1) rot from rotEntries rot)
    · simpa [frame, curv, curvatures, order, family] using And.intro (principalMem idx) (principalRate idx)
  have moment := moments count (physicalPoint center) site.1 site.2 chart
  have checks := bounds.curvature _ _ inside
  exact ⟨frame, curv, fullOrth.comp (order count) (order count).injective, fun slot => (per slot).1,
    fun slot => (per slot).2, moment.1.trans_le checks.2.1, by rw [show fiberTrace curv = geom.trace from moment.2]; exact checks.2.2⟩

end Cartan.PhysicalBochnerChamberSpectrum
