import Cartan.Lib.FoldedOrbitSamplePatchMean
import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.CylinderInteriorPartialJets
import Cartan.Lib.FoldedRoundSectionRegularity

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.FoldedPrincipalMeridianMean

open Folded Round FoldedEndpointOrbitTangents FoldedEndpointMeridianTrace FoldedEndpointPrincipalFrame

theorem normal_continuous {physical : Field (Vec 4)} {site : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) site) (unit : ‖uncurry (compactNormal physical) site‖ = 1) :
    ContinuousAt (uncurry (compactNormal physical)) site := by
  let raw := fun loc : ℝ × ℝ => FoldedMeridianCofactor.areaNormal (uncurry physical loc)
    (uncurry (derivAxis 0 physical) loc) (uncurry (derivAxis 1 physical) loc)
  have rawReg : ContDiffAt ℝ ∞ raw site := FoldedMeridianCofactor.area_smooth smooth
    (CylinderInteriorPartialJets.axis_regular 0 (order := ∞) (by simpa using smooth))
    (CylinderInteriorPartialJets.axis_regular 1 (order := ∞) (by simpa using smooth))
  have nonzero : raw site ≠ 0 := by
    intro zero
    change ‖direction (raw site)‖ = 1 at unit
    simp [zero,direction] at unit
  exact (FoldedRoundSectionRegularity.direction_smooth rawReg nonzero).continuousAt

theorem trace {size : ℕ} {physical : Field (Vec 4)} {site : ℝ × ℝ} (inside : interior site.1 site.2)
    (smooth : ContDiffAt ℝ 2 (uncurry physical) site) (rank : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) (positive : 0 < physical site.1 site.2 2)
    (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index) {surface : Set (Vec (size+1+6))}
    (contains : ∀ arg : ℝ × ℝ, interior arg.1 arg.2 → ContainsOrbit surface (uncurry physical arg))
    {patch : Patch (size+1+4) (size+1+6)}
    (here : patch.At surface (meridianPoint (axis (0 : Fin (size+1))) (uncurry physical site))) :
    let oriented := meridianPoint (axis (0 : Fin (size+1))) (compactNormal physical site.1 site.2)
    NormalAt patch oriented ∧ mean patch.chart patch.base oriented = (physicalGeometry (size+1) physical site.1 site.2).trace := by
  let vector := axis (0 : Fin (size+1))
  let sample := physical site.1 site.2
  let normal := compactNormal physical site.1 site.2
  have vectorUnit : ‖vector‖ = 1 := by simp [vector,axis]
  let place := PhysicalGraphPlacement.meridian vector vectorUnit
  have onOrbit := contains site inside
  obtain ⟨normalUnit,perp,vel,acc,orth,jets,orthNormal,merTrace⟩ :=
    FiniteMeridianCurveTrace.orthonormal_curves physical inside smooth rank unit
  let frame : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (vel index))
    (Sum.elim (rotationTangent (size+1)) (fun index => axialVector (axis index.succ)))
  let bend : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place (acc index))
    (Sum.elim (rotationBend (size+1) sample) (fun _ => axialVector (-(sample 2)⁻¹ • vector)))
  have maps : MapsTo place (positiveImage physical) surface := by
    rintro _ ⟨arg,interiorArg,rfl⟩
    change meridianPoint vector (uncurry physical arg) ∈ surface
    simpa only [FoldedOrbitSymmetries.act_identity] using contains arg interiorArg vector vectorUnit 1
  have curves (idx) : SurfaceCurveJet surface (place sample) (frame idx) (bend idx) := by
    rcases idx with mer | (rot | fiber)
    · exact FoldedOrbitSamplePatchMean.move_curve place.toContinuousLinearMap maps (jets mer)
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
  have count : Fintype.card (Fin 2 ⊕ (Fin 3 ⊕ Fin size)) = size+1+4 := by simp; omega
  have contracted := here.trace_curve_frame curves count (placed_orthonormal orth) (place normal) tested
  change NormalAt patch (place normal) ∧ _
  refine ⟨⟨(place.norm_map _).trans normalUnit,?_,fun index => contracted.1 (axis index)⟩,contracted.2.trans ?_⟩
  · rw [here.1]; exact (place.inner_map_map ..).trans perp
  · simp only [bend,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,LinearIsometry.inner_map_map]
    change (∑ idx, ⟪acc idx,normal⟫_ℝ) + ((∑ idx : Fin 3, ⟪rotationBend _ sample idx,meridianPoint vector normal⟫_ℝ) +
      ∑ _ : Fin size, ⟪axialVector (-(sample 2)⁻¹ • vector),meridianPoint vector normal⟫_ℝ) = _
    simp only [rotation_pair,axial_pair _ vectorUnit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [merTrace,← add_assoc]; rfl

end Cartan.FoldedPrincipalMeridianMean
