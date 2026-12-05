import Cartan.Lib.FoldedEndpointPrincipalFrame
import Cartan.Lib.FiniteMeridianCurveTrace
import Cartan.Lib.FoldedHessianMeridianJet

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedOrbitSamplePatchMean

open Round Folded FoldedEndpointOrbitTangents FoldedEndpointMeridianTrace FoldedEndpointPrincipalFrame

theorem move_curve {small large : ℕ} (linear : Vec small →L[ℝ] Vec large) {source : Set (Vec small)}
    {target : Set (Vec large)} (maps : MapsTo linear source target) {point speed bend : Vec small}
    (jet : SurfaceCurveJet source point speed bend) : SurfaceCurveJet target (linear point) (linear speed) (linear bend) := by
  obtain ⟨curve,hc,contained⟩ := jet
  exact ⟨_,hc.map linear,contained.mono fun _ hm => maps hm⟩

theorem patch_mean {size : ℕ} {physical : Field (Vec 4)} {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (smooth : ContDiffAt ℝ 2 (uncurry physical) site) (rank : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) (positive : 0 < physical site.1 site.2 2)
    (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index)
    (motion : Vec (size+1+6) →ₗᵢ[ℝ] Vec (size+1+6)) {surface : Set (Vec (size+1+6))}
    (contains : ∀ arg : ℝ × ℝ, interior arg.1 arg.2 → ContainsOrbit (motion ⁻¹' surface) (uncurry physical arg))
    {patch : Patch (size+1+4) (size+1+6)}
    (here : patch.At surface (motion (meridianPoint (axis (0 : Fin (size+1))) (uncurry physical site)))) :
    ∃ normal, NormalAt patch normal ∧ mean patch.chart patch.base normal = (physicalGeometry (size+1) physical site.1 site.2).trace := by
  let vector := axis (0 : Fin (size+1))
  let sample := physical site.1 site.2
  let normal := compactNormal physical site.1 site.2
  have vectorUnit : ‖vector‖ = 1 := by simp [vector,axis]
  let place := PhysicalGraphPlacement.meridian vector vectorUnit
  let source := motion ⁻¹' surface
  have onOrbit := contains site inside
  obtain ⟨normalUnit,perp,vel,acc,orth,jets,orthNormal,merTrace⟩ :=
    FiniteMeridianCurveTrace.orthonormal_curves physical inside smooth rank unit
  let frame : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (vel index))
    (Sum.elim (rotationTangent (size+1)) (fun index => axialVector (axis index.succ)))
  let bend : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (acc index))
    (Sum.elim (rotationBend (size+1) sample) (fun _ => axialVector (-(sample 2)⁻¹ • vector)))
  have maps : MapsTo place (positiveImage physical) source := by
    rintro _ ⟨arg,interiorArg,rfl⟩
    change meridianPoint vector (uncurry physical arg) ∈ motion ⁻¹' surface
    simpa only [FoldedOrbitSymmetries.act_identity] using contains arg interiorArg vector vectorUnit 1
  have curves (idx) : SurfaceCurveJet source (place sample) (frame idx) (bend idx) := by
    rcases idx with mer | (rot | fiber)
    · exact move_curve place.toContinuousLinearMap maps (jets mer)
    · have distinct : FoldedEndpointRotationArcs.difference rot (Polar.eigenvalues sample) ≠ 0 := by
        intro zero
        have ratio := FoldedEndpointRotationArcs.gap_ratio rot sample sample
        rw [zero,zero_div,div_self (gaps rot).ne'] at ratio
        norm_num at ratio
      exact rotation_curve vector rot distinct onOrbit vectorUnit
    · exact axial_curve vectorUnit (by simp [axis]) (successor_orthogonal fiber) positive onOrbit
  have tested (idx) : ⟪frame idx,place normal⟫_ℝ = 0 := by
    rcases idx with mer | (rot | fiber)
    · exact (place.inner_map_map ..).trans (orthNormal mer)
    · exact rotation_meridian vector rot normal
    · exact axial_meridian _ _ (successor_orthogonal fiber) normal
  have total : ∑ idx, ⟪bend idx,place normal⟫_ℝ = (physicalGeometry (size+1) physical site.1 site.2).trace := by
    simp only [bend,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,LinearIsometry.inner_map_map]
    change (∑ idx, ⟪acc idx,normal⟫_ℝ) + ((∑ idx : Fin 3, ⟪rotationBend _ sample idx,meridianPoint vector normal⟫_ℝ) +
      ∑ _ : Fin size, ⟪axialVector (-(sample 2)⁻¹ • vector),meridianPoint vector normal⟫_ℝ) = _
    simp only [rotation_pair,axial_pair _ vectorUnit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [merTrace,← add_assoc]; rfl
  have turned (idx) := move_curve motion.toContinuousLinearMap (show MapsTo motion source surface from fun _ member => member) (curves idx)
  have count : Fintype.card (Fin 2 ⊕ (Fin 3 ⊕ Fin size)) = size+1+4 := by simp; omega
  have testedTurn (idx) : ⟪motion (frame idx),motion (place normal)⟫_ℝ = 0 := (motion.inner_map_map ..).trans (tested idx)
  have frameOrth : Orthonormal ℝ frame := placed_orthonormal orth
  have turnedOrth : Orthonormal ℝ (fun idx => motion (frame idx)) :=
    ⟨fun idx => (motion.norm_map _).trans (frameOrth.1 idx),fun _ _ neq => (motion.inner_map_map ..).trans (frameOrth.2 neq)⟩
  have contracted := here.trace_curve_frame turned count turnedOrth (motion (place normal)) testedTurn
  refine ⟨motion (place normal),⟨by rw [motion.norm_map,place.norm_map,normalUnit], ?_,fun idx => contracted.1 (axis idx)⟩, ?_⟩
  · rw [here.1]; exact (motion.inner_map_map ..).trans ((place.inner_map_map ..).trans perp)
  · exact contracted.2.trans ((Finset.sum_congr rfl fun idx _ => motion.inner_map_map (bend idx) (place normal)).trans total)

theorem geometry_germ {first second : Field (Vec 4)} {site : ℝ × ℝ}
    (agree : uncurry first =ᶠ[𝓝 site] uncurry second) (dim : ℕ) :
    physicalGeometry dim first site.1 site.2 = physicalGeometry dim second site.1 site.2 := by
  have vel (index : Fin 2) := (FoldedHessianMeridianJet.axis_germ agree index).self_of_nhds
  have acc (row col : Fin 2) := (FoldedHessianMeridianJet.axis_germ (FoldedHessianMeridianJet.axis_germ agree col) row).self_of_nhds
  have same := agree.self_of_nhds
  simp only [uncurry] at vel acc same
  simp only [physicalGeometry,compactNormal,same,vel,acc]

theorem local_patch_mean {size : ℕ} {physical : Field (Vec 4)} {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (smooth : ContDiffAt ℝ 2 (uncurry physical) site) (rank : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) (positive : 0 < physical site.1 site.2 2)
    (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index)
    (motion : Vec (size+1+6) →ₗᵢ[ℝ] Vec (size+1+6)) {surface : Set (Vec (size+1+6))}
    (contains : ∀ᶠ arg in 𝓝 site, ContainsOrbit (motion ⁻¹' surface) (uncurry physical arg))
    {patch : Patch (size+1+4) (size+1+6)}
    (here : patch.At surface (motion (meridianPoint (axis (0 : Fin (size+1))) (uncurry physical site)))) :
    ∃ normal, NormalAt patch normal ∧ mean patch.chart patch.base normal = (physicalGeometry (size+1) physical site.1 site.2).trace := by
  classical
  let good := fun point => ContainsOrbit (motion ⁻¹' surface) point
  let localField : Field (Vec 4) := fun beta label => if good (physical beta label) then physical beta label else uncurry physical site
  have agree : uncurry localField =ᶠ[𝓝 site] uncurry physical := contains.mono fun arg hm => if_pos hm
  have atSite : localField site.1 site.2 = physical site.1 site.2 := agree.self_of_nhds
  rw [← geometry_germ agree]
  have localRank : Injective (fderiv ℝ (uncurry localField) site) := by rw [agree.fderiv_eq]; exact rank
  apply patch_mean (physical := localField) inside (smooth.congr_of_eventuallyEq agree) localRank
    ((agree.fun_comp norm).trans unit) (atSite.symm ▸ positive) (atSite.symm ▸ gaps) motion
  · intro arg _; change good (if good _ then _ else _)
    split <;> first | assumption | exact contains.self_of_nhds
  · simpa only [uncurry,atSite] using here

end Cartan.FoldedOrbitSamplePatchMean
