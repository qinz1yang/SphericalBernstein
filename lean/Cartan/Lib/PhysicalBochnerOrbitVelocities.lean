import Cartan.Lib.PhysicalBochnerSurfaceTrace
import Cartan.Lib.FoldedEndpointPrincipalFrame
import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalDistanceSectionNormal
import Cartan.Lib.PhysicalPrincipalOrbitBlocks
import Cartan.Lib.FoldedMatrixAmbientBlocks

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalBochnerOrbitVelocities

open EuclidVar.Analysis.GeometricMeasure.Submanifold PhysicalBochnerSurfaceTrace PhysicalBochnerTubeDifferential
open Round Folded FoldedEndpointRotationArcs FoldedEndpointOrbitTangents FoldedBindingAmbient
open PhysicalDistanceBochnerForms PhysicalChamberForms PhysicalSectionRealization

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {distance : Vec (dim + 6) → ℝ}

theorem rotation_maps (tube : PhysicalSignedTube.SignedTube dim center normal) (rot : specialOrthogonalGroup (Fin 3) ℝ)
    (orthogonal : orthogonalGroup (Fin dim) ℝ) : MapsTo (act rot orthogonal) (centerSet dim center) (centerSet dim center) :=
  fun point hp => (tube.invariantImage rot orthogonal).subset ⟨point, hp, rfl⟩

theorem placed_mem [NeZero dim] (tube : PhysicalSignedTube.SignedTube dim center normal) {site : ℝ × ℝ}
    (inside : site ∈ chamber) (vector : Vec dim) (unit : ‖vector‖ = 1) :
    meridianPoint vector (physicalPoint center site.1 site.2) ∈ centerSet dim center := by
  obtain ⟨orthogonal, moved⟩ := Polar.exists_axial_orthogonal (sectionAxis dim) vector ((sectionAxis_unit dim).trans unit.symm)
  have eqn := FoldedOrbitSymmetries.act_meridian 1 orthogonal (sectionAxis dim) (physicalPoint center site.1 site.2)
  rw [moved, meridian_eq_section, FoldedOrbitSymmetries.act_identity] at eqn
  rw [← eqn]
  exact rotation_maps tube _ _ (PhysicalHeightSection.section_mem tube (PhysicalChamberOrbitSigns.mem_box inside).1
    (PhysicalChamberOrbitSigns.mem_box inside).2)

theorem scaled_path {field : Vec (dim + 6) → Vec (dim + 6)} {surface : Set (Vec (dim + 6))} {modelDim : ℕ}
    (charts : IsEuclideanSubmanifold (E := Vec modelDim) 2 surface) {pos vel : Vec (dim + 6)}
    (diff : DifferentiableAt ℝ field pos) {path values : ℝ → Vec (dim + 6)}
    (start : path 0 = pos) (lands : ∀ᶠ time in 𝓝 0, path time ∈ surface)
    (agrees : field ∘ path =ᶠ[𝓝 0] values) {scale normalScale : ℝ} (nonzero : scale ≠ 0)
    (baseRate : HasDerivAt path (scale • vel) 0) (normalRate : HasDerivAt values (normalScale • vel) 0) :
    vel ∈ tangentSpaceT surface pos ∧ fderiv ℝ field pos vel = (normalScale / scale) • vel := by
  have speedMem := SlabGaugeTangentGeometry.curve_velocity charts baseRate lands
  rw [start] at speedMem
  have mem := (tangentSpaceT surface pos).smul_mem scale⁻¹ speedMem
  have rate := ((diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 baseRate start.symm).congr_of_eventuallyEq agrees.symm).unique normalRate
  rw [map_smul] at rate
  have cancel := congrArg (fun vec : Vec (dim + 6) => scale⁻¹ • vec) rate
  simpa [smul_smul, nonzero, div_eq_inv_mul] using And.intro mem cancel

theorem rotation_path (vector : Vec dim) (sample : Vec 4) (pole : Fin 3) :
    let path := fun step => act (rotation pole step) 1 (meridianPoint vector sample)
    path 0 = meridianPoint vector sample ∧
    HasDerivAt path ((difference pole (Polar.eigenvalues sample) * √2) • rotationTangent dim pole) 0 := by
  let coords := FoldedMatrixAmbientBlocks.coordMap
  let vals := Polar.eigenvalues sample
  have off : coords (offAxis pole) = √2 • axis (offSlot pole) := by
    ext slot; fin_cases pole <;> fin_cases slot <;> norm_num [coords, FoldedMatrixAmbientBlocks.coordMap,
      frameCoords, offAxis, offSlot, axis, PiLp.single_apply]
  have jet := (rotation_jet pole vals).map coords
  let path := fun step => act (rotation pole step) 1 (meridianPoint vector sample)
  have moved (time : ℝ) : path time = pack dim (sample 2 • vector,
      coords ((rotation pole time).val * diagonal vals * (rotation pole time).valᵀ), sample 3) := by
    apply (targetCoords dim).eq_symm_apply.mpr
    rw [show targetCoords dim (path time) = _ from PhysicalFoldedBlockTests.placed_blocks ..]
    change (_, frameCoords ((rotation pole time).val * (frame !₂[sample 0,sample 1,0,0,0]).val * _), _) = _
    rw [Polar.section_frame_diagonal]; rfl
  have curve := ((CurveJet.const (sample 2 • vector)).prod (jet.prod (CurveJet.const (sample 3)))).map (pack dim).toContinuousLinearMap
  have certified := curve.congr (Eventually.of_forall moved)
  constructor
  · change path 0 = _
    rw [certified.at_zero]
    apply (targetCoords dim).injective
    rw [meridian_blocks]
    change (targetCoords dim) ((targetCoords dim).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    congr 2
    change frameCoords (diagonal vals) = _
    rw [show diagonal vals = (frame !₂[sample 0,sample 1,0,0,0]).val from (Polar.section_frame_diagonal sample).symm]
    exact frame.symm_apply_apply _
  · convert certified.velocity using 1
    change _ = pack dim (0, coords (difference pole vals • offAxis pole), 0)
    rw [map_smul, off, smul_smul, rotationTangent, ← map_smul]; simp [vals]

theorem axis_path {size : ℕ} (vector fiber : Vec size) (sample : Vec 4) :
    let path := fun step => meridianPoint (Cylinder.greatCircle vector fiber step) sample
    path 0 = meridianPoint vector sample ∧ HasDerivAt path (sample 2 • axialVector fiber) 0 := by
  let linear := (pack size).toContinuousLinearMap
  let jet := (Cylinder.greatCircle_jet vector fiber).velocity.const_smul (sample 2)
  let fixed := (FoldedBindingMatrix.diagonal (sample 0) (sample 1), sample 3)
  have deriv := linear.hasFDerivAt.comp_hasDerivAt 0 (jet.prodMk (hasDerivAt_const 0 fixed))
  constructor
  · change meridianPoint (Cylinder.greatCircle vector fiber 0) sample = _
    rw [(Cylinder.greatCircle_jet vector fiber).at_zero]
  · apply HasDerivAt.congr_of_eventuallyEq (f := fun step => linear (sample 2 • Cylinder.greatCircle vector fiber step, fixed))
    · convert deriv using 1 <;> try rfl
      change sample 2 • pack size (fiber, 0, 0) = pack size (sample 2 • fiber, 0)
      rw [← map_smul]; simp
    · exact Eventually.of_forall fun step => (targetCoords size).eq_symm_apply.mpr (meridian_blocks _ _)

theorem orbit_entries {count : ℕ} {center : PhysicalCenter} {normal : Vec (count + 1 + 6) → Vec (count + 1 + 6)}
    {distance : Vec (count + 1 + 6) → ℝ} (row : count + 1 = 4 ∨ count + 1 = 6)
    (tube : PhysicalSignedTube.SignedTube (count + 1) center normal) (bounds : ChamberBounds (count + 1) center)
    (coord : TubeCoordinate (count + 1) center normal distance) {site : ℝ × ℝ} (inside : site ∈ chamber) :
    let vector := axis (0 : Fin (count + 1))
    let pos := meridianPoint vector (physicalPoint center site.1 site.2)
    let geom := geometry (count + 1) center site.1 site.2
    let entry := fun vel (curv : ℝ) => vel ∈ tangentSpaceT (centerSet (count + 1) center) pos ∧
      fderiv ℝ (gradient distance) pos vel = -curv • vel
    (∀ slot, entry (rotationTangent (count + 1) slot) (geom.gapCurv slot)) ∧
    ∀ slot : Fin count, entry (axialVector (axis slot.succ)) geom.axialCurv := by
  let vector := axis (0 : Fin (count + 1))
  let sample := physicalPoint center site.1 site.2
  let nor := compactNormal (physicalPoint center) site.1 site.2
  have unit : ‖vector‖ = 1 := by simp [vector, axis]
  have foot := placed_mem tube inside vector unit
  have sectionEq (vec : Vec (count + 1)) (hv : ‖vec‖ = 1) : gradient distance (meridianPoint vec sample) = meridianPoint vec nor :=
    (center_read coord (placed_mem tube inside vec hv)).2.trans (tube.sectionNormal _ _ inside _ hv)
  obtain ⟨_, axial, gaps⟩ := PhysicalPrincipalOrbitBlocks.nondegenerate (by omega : 0 < count) bounds inside
  have diff := (gradient_regular coord.1).differentiable (by decide) (meridianPoint vector sample)
  constructor
  · intro pole
    have delta : difference pole (Polar.eigenvalues sample) ≠ 0 := by
      intro zero
      have eqn := gap_ratio pole sample sample
      rw [zero, zero_div, div_self (gaps pole)] at eqn; norm_num at eqn
    have eqn := scaled_path (center_charts row tube) diff (rotation_path vector sample pole).1
      (Eventually.of_forall fun time => rotation_maps tube (rotation pole time) 1 foot)
      (Eventually.of_forall fun time => by
        change gradient distance (act (rotation pole time) 1 (meridianPoint vector sample)) = act (rotation pole time) 1 (meridianPoint vector nor)
        rw [(center_read coord (rotation_maps tube _ _ foot)).2, tube.rotatedNormal _ _ _ foot,
          tube.sectionNormal _ _ inside vector unit]) (mul_ne_zero delta (by positivity))
      (rotation_path vector sample pole).2 (rotation_path vector nor pole).2
    refine ⟨eqn.1, eqn.2.trans ?_⟩
    rw [mul_div_mul_right _ _ (by positivity : (√2:ℝ) ≠ 0), gap_ratio]
    change _ = -(-(gap nor.ofLp pole / gap sample.ofLp pole)) • _
    rw [neg_neg]
  · intro slot
    let fiber := axis slot.succ
    have fiberUnit : ‖fiber‖ = 1 := by simp [fiber, axis]
    have circleUnit (time) := Cylinder.greatCircle_norm unit fiberUnit (FoldedEndpointPrincipalFrame.successor_orthogonal slot) time
    have eqn := scaled_path (center_charts row tube) diff (axis_path vector fiber sample).1
      (Eventually.of_forall fun time => placed_mem tube inside _ (circleUnit time))
      (Eventually.of_forall fun time => sectionEq _ (circleUnit time)) axial
      (axis_path vector fiber sample).2 (axis_path vector fiber nor).2
    refine ⟨eqn.1, eqn.2.trans ?_⟩
    change (nor 2 / sample 2) • _ = -(-nor 2 / sample 2) • _
    rw [neg_div, neg_neg]

end Cartan.PhysicalBochnerOrbitVelocities
