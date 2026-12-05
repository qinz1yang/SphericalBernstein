import Cartan.Lib.FoldedGateChamberOrientation
import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.RoundCodimensionTwoFrame

noncomputable section

open Set Filter Function Topology InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedMeridianLevelConormal

open Round Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedGateChamberOrientation
open FoldedEndpointPrincipalFrame FoldedEndpointOrbitTangents FoldedEndpointMeridianTrace

set_option maxHeartbeats 1000000

theorem contains {dim : ℕ} {moving : MovingData} {rows : BandRows} {surface : Set (Sphere (dim+5))} {height : Field ℝ}
    (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim)) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (pres : Presentation dim (roundSection moving rows) surface height)
    (site : ℝ × ℝ) (inside : site ∈ chamber) :
    ContainsOrbit (inSpace surface) (uncurry (physicalAngularGraph (parameter dim) (roundSection moving rows) height) site) := by
  let physical := physicalAngularGraph (parameter dim) (roundSection moving rows) height
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩
  have length := FoldedEndpointGraphChart.unit_sample positive tube regular buffer height inside.1 valid
  intro vector unit rotation
  let point : Sphere (dim+5) := ⟨_,mem_sphere_zero_iff_norm.mpr ((FoldedGraphTargets.target_norm rotation vector unit (physical site.1 site.2)).trans length)⟩
  refine ⟨point,?_,rfl⟩
  rw [← pres.image]
  exact subset_closure ⟨site.1,inside.1,site.2,valid,vector,unit,rotation,rfl⟩

theorem multiple {size : ℕ} {physical : Field (Vec 4)} {site : ℝ × ℝ} (inside : site ∈ chamber)
    (smooth : ContDiffAt ℝ 2 (uncurry physical) site) (rank : Injective (fderiv ℝ (uncurry physical) site))
    (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry physical arg‖ = 1) (positive : 0 < physical site.1 site.2 2)
    (gaps : ∀ index, 0 < gap (physical site.1 site.2).ofLp index) {surface : Set (Sphere (size+1+5))}
    (cover : ∀ arg ∈ chamber, ContainsOrbit (inSpace surface) (uncurry physical arg))
    {level : Vec (size+1+6) → ℝ} (vanish : ∀ point ∈ inSpace surface, level point = 0)
    (diff : DifferentiableAt ℝ level (place size (uncurry physical site)))
    (radial : inner ℝ (gradient level (place size (uncurry physical site))) (place size (uncurry physical site)) = 0) :
    ‖uncurry (compactNormal physical) site‖ = 1 ∧
      ∃ scalar : ℝ, scalar • place size (uncurry (compactNormal physical) site) = gradient level (place size (uncurry physical site)) := by
  let vector := baseAxis size
  let sample := physical site.1 site.2
  let normal := compactNormal physical site.1 site.2
  obtain ⟨normalUnit,perp,vel,acc,orth,jets,orthNormal,_⟩ := FiniteMeridianCurveTrace.orthonormal_curves physical inside smooth rank unit
  refine ⟨normalUnit,?_⟩
  let frame : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place size (vel index))
    (Sum.elim (rotationTangent (size+1)) (fun index => axialVector (axis index.succ)))
  let bend : Fin 2 ⊕ (Fin 3 ⊕ Fin size) → Vec (size+1+6) := Sum.elim (fun index => place size (acc index))
    (Sum.elim (rotationBend (size+1) sample) (fun _ => axialVector (-(sample 2)⁻¹ • vector)))
  have maps : MapsTo (place size) (positiveImage physical) (inSpace surface) := by
    rintro _ ⟨arg,interiorArg,rfl⟩
    change meridianPoint vector (uncurry physical arg) ∈ inSpace surface
    simpa only [FoldedOrbitSymmetries.act_identity] using cover arg interiorArg vector (baseAxis_unit size) 1
  have curves (idx) : SurfaceCurveJet (inSpace surface) (place size sample) (frame idx) (bend idx) := by
    rcases idx with mer | (rot | fiber)
    · exact FoldedOrbitSamplePatchMean.move_curve (place size).toContinuousLinearMap maps (jets mer)
    · have distinct : FoldedEndpointRotationArcs.difference rot (Polar.eigenvalues sample) ≠ 0 := by
        intro zero
        have ratio := FoldedEndpointRotationArcs.gap_ratio rot sample sample
        rw [zero,zero_div,div_self (gaps rot).ne'] at ratio
        norm_num at ratio
      exact rotation_curve vector rot distinct (cover site inside) (baseAxis_unit size)
    · exact axial_curve (baseAxis_unit size) (by simp [axis]) (successor_orthogonal fiber) positive (cover site inside)
  have tested (idx) : ⟪frame idx,place size normal⟫_ℝ = 0 := by
    rcases idx with mer | (rot | fiber)
    · exact ((place size).inner_map_map ..).trans (orthNormal mer)
    · exact rotation_meridian vector rot normal
    · exact axial_meridian _ _ (successor_orthogonal fiber) normal
  apply normal_multiple_of_frame (frame := frame) (pos := place size sample) (by simp; omega) (placed_orthonormal orth)
  · apply norm_ne_zero_iff.mp
    rw [(place size).norm_map,show ‖sample‖ = 1 from unit.self_of_nhds]; norm_num
  · apply norm_ne_zero_iff.mp
    change ‖place size normal‖ ≠ 0
    rw [(place size).norm_map,show ‖normal‖ = 1 from normalUnit]; norm_num
  · intro idx
    obtain ⟨curve,jet,member⟩ := curves idx
    exact (jet.sphere_constraints (member.mono fun _ hit => RoundVar.norm_of_mem_inSpace hit)).1
  · exact tested
  · intro idx
    obtain ⟨curve,jet,member⟩ := curves idx
    have chain := (jet.at_zero.symm ▸ diff.hasFDerivAt).comp_hasDerivAt 0 jet.velocity
    have germ : level ∘ curve =ᶠ[𝓝 0] fun _ => (0:ℝ) := member.mono fun _ hit => vanish _ hit
    rw [real_inner_comm,inner_gradient_left]
    change fderiv ℝ level (place size sample) (frame idx) = 0
    simpa only [jet.at_zero] using (chain.congr_of_eventuallyEq germ.symm).unique (hasDerivAt_const 0 (0:ℝ))
  · exact ((place size).inner_map_map ..).trans perp
  · exact (real_inner_comm ..).trans radial

theorem presentation_multiple {size : ℕ} {moving : MovingData} {rows : BandRows}
    {surface : Set (Sphere (size+1+5))} {height : Field ℝ} (positive : 0 < parameter (size+1))
    (tube : BufferedTube moving (parameter (size+1))) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) (pres : Presentation (size+1) (roundSection moving rows) surface height)
    {level : Vec (size+1+6) → ℝ} (vanish : ∀ point ∈ inSpace surface, level point = 0) :
    let physical := physicalAngularGraph (parameter (size+1)) (roundSection moving rows) height
    ∀ site ∈ chamber, let point := place size (uncurry physical site)
      DifferentiableAt ℝ level point → inner ℝ (gradient level point) point = 0 →
      ContDiffAt ℝ ∞ (uncurry physical) site ∧ ‖uncurry (compactNormal physical) site‖ = 1 ∧
        ∃ scalar : ℝ, scalar • place size (uncurry (compactNormal physical) site) = gradient level point := by
  intro physical site inside point diff radial
  have broad (time label : ℝ) (valid : label ∈ labels) : |height time label| ≤ 1/2^18 :=
    (pres.jet.1 time label valid).trans (by norm_num)
  have reg := FoldedEndpointPrincipalMeridian.regular positive tube regular buffer pres.smoothHeight broad
  have immersed := FoldedEndpointPrincipalMeridian.immersed_graph positive tube regular buffer pres.smoothHeight broad (site := site) inside
  have near : ∀ᶠ arg in 𝓝 site, arg ∈ chamber := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  exact ⟨immersed.1,multiple inside (immersed.1.of_le (by simp)) immersed.2 (near.mono fun arg hit => (reg arg.1 arg.2 hit).2.1)
    (reg _ _ inside).2.2.2.1 (reg _ _ inside).2.2.2.2 (contains positive tube regular buffer pres) vanish diff radial⟩

end Cartan.FoldedMeridianLevelConormal
