import Cartan.Lib.FoldedPrincipalMeridianMean
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedEndpointOrbitClosure
import Cartan.Lib.ConnectedPatchNormalSigns
import Cartan.Lib.FoldedGateNormalChart

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateChamberOrientation

open Round Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart

abbrev chamber : Set (ℝ × ℝ) := Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6)

abbrev baseAxis (size : ℕ) := axis (0 : Fin (size+1))

theorem baseAxis_unit (size : ℕ) : ‖baseAxis size‖ = 1 := by simp [baseAxis,axis]

abbrev place (size : ℕ) := PhysicalGraphPlacement.meridian (baseAxis size) (baseAxis_unit size)

structure PrincipalFrame (size : ℕ) (physical : Field (Vec 4)) (carrier : Set (Vec (size+1+6))) : Prop where
  smooth : ∀ site ∈ chamber, ContDiffAt ℝ ∞ (uncurry physical) site
  member : ∀ site ∈ chamber, place size (uncurry physical site) ∈ carrier
  trace : ∀ site ∈ chamber, ∀ patch : Patch (size+1+4) (size+1+6), patch.At carrier (place size (uncurry physical site)) →
    let oriented := place size (uncurry (compactNormal physical) site)
    NormalAt patch oriented ∧ mean patch.chart patch.base oriented = (physicalGeometry (size+1) physical site.1 site.2).trace

theorem solution_frame {size : ℕ} {moving : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube moving (parameter (size+1)))
    (rowsReg : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {force time map height} (solution : Solution (size+1) (roundSection moving rows) force time map height)
    (jet : ClosedJet (parameter (size+1)) (roundSection moving rows) height) :
    PrincipalFrame size (physicalAngularGraph (parameter (size+1)) (roundSection moving rows) height) (inSpace (range map)) := by
  let physical := physicalAngularGraph (parameter (size+1)) (roundSection moving rows) height
  have bound (clock label : ℝ) (hit : label ∈ labels) : |height clock label| ≤ 1/2^18 :=
    (jet.1 clock label hit).trans (by norm_num)
  have regular := FoldedEndpointPrincipalMeridian.regular positive tube rowsReg buffer solution.smoothHeight bound
  have immersed {site : ℝ × ℝ} (hit : site ∈ chamber) :=
    FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsReg buffer solution.smoothHeight bound (site := site) hit
  have contains (site : ℝ × ℝ) (inside : interior site.1 site.2) :
      FoldedEndpointOrbitTangents.ContainsOrbit (inSpace (range map)) (uncurry physical site) := by
    intro vector unit rotation
    have length := (FoldedGraphTargets.target_norm rotation vector unit (physical site.1 site.2)).trans (regular _ _ inside).2.1
    let point : Sphere (size+1+5) := ⟨_,mem_sphere_zero_iff_norm.mpr length⟩
    refine ⟨point,?_,rfl⟩
    rw [solution.image]
    exact subset_closure ⟨site.1,inside.1,site.2,⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩,vector,unit,rotation,rfl⟩
  refine ⟨fun _ hit => (immersed hit).1,?_,?_⟩
  · intro site hit
    change meridianPoint (baseAxis size) (uncurry physical site) ∈ inSpace (range map)
    simpa only [FoldedOrbitSymmetries.act_identity] using contains site hit (baseAxis size) (baseAxis_unit size) 1
  · intro site hit patch here
    have sample := regular _ _ hit
    have near : chamber ∈ 𝓝 site := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hit
    exact FoldedPrincipalMeridianMean.trace (physical := physical) hit ((immersed hit).1.of_le (by simp)) (immersed hit).2
      (by filter_upwards [near] with arg inside; exact (regular arg.1 arg.2 inside).2.1) sample.2.2.2.1 sample.2.2.2.2 contains here

theorem choose_canonical {size : ℕ} {physical : Field (Vec 4)} {surface : Set (Sphere (size+1+5))}
    (frame : PrincipalFrame size physical (inSpace surface)) (regular : Regular (size+1+4) (inSpace surface))
    {given : Vec (size+1+6) → Vec (size+1+6)} (cont : ContinuousOn given (inSpace surface))
    (unit : UnitNormal (size+1+4) (inSpace surface) given) :
    ∃ normal : Vec (size+1+6) → Vec (size+1+6), ContinuousOn normal (inSpace surface) ∧
      UnitNormal (size+1+4) (inSpace surface) normal ∧ ∀ site ∈ chamber,
        normal (place size (uncurry physical site)) = place size (uncurry (compactNormal physical) site) := by
  let pos := place size ∘ uncurry physical
  let orient := place size ∘ uncurry (compactNormal physical)
  have data (site : ℝ × ℝ) (hit : site ∈ chamber) : ‖orient site‖ = 1 ∧
      (given (pos site) = orient site ∨ given (pos site) = -orient site) := by
    obtain ⟨patch, here⟩ := regular _ (frame.member _ hit)
    have oriented := (frame.trace _ hit patch here).1
    exact ⟨oriented.1,RoundPatchNormalLine.unit_unique (fun _ hv => RoundVar.norm_of_mem_inSpace hv) here oriented (unit.2 _ _ here)⟩
  have posCont : ContinuousOn pos chamber := fun site hit =>
    ((place size).continuous.continuousAt.comp (frame.smooth site hit).continuousAt).continuousWithinAt
  have orientCont : ContinuousOn orient chamber := by
    intro site hit
    have length : ‖uncurry (compactNormal physical) site‖ = 1 := ((place size).norm_map _).symm.trans (data site hit).1
    exact ((place size).continuous.continuousAt.comp (FoldedPrincipalMeridianMean.normal_continuous (frame.smooth site hit) length)).continuousWithinAt
  rcases ConnectedPatchNormalSigns.constant_choice (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (cont.comp posCont (fun site hit => frame.member site hit)) orientCont
    (fun site hit => (data site hit).1) (fun site hit => (data site hit).2) with same | opposite
  · exact ⟨given,cont,unit,fun _ hit => same hit⟩
  · refine ⟨-given,cont.neg,ConnectedPatchNormalSigns.unit_neg unit,?_⟩
    intro site hit
    have eqn : given (pos site) = -orient site := opposite hit
    change -given (pos site) = orient site
    rw [eqn,neg_neg]

theorem all_axes {size : ℕ} {physical : Field (Vec 4)} {surface : Set (Sphere (size+1+5))} {normal}
    (frame : PrincipalFrame size physical (inSpace surface)) (signed : SignedHypersurface (size+1) surface normal)
    (canonical : ∀ site ∈ chamber, normal (place size (uncurry physical site)) = place size (uncurry (compactNormal physical) site))
    (beta label : ℝ) (inside : interior beta label) (vector : Vec (size+1)) (unit : ‖vector‖ = 1) :
    normal (meridianPoint vector (physical beta label)) = meridianPoint vector (compactNormal physical beta label) := by
  obtain ⟨motion,effect⟩ := Polar.exists_axial_orthogonal (baseAxis size) vector ((baseAxis_unit size).trans unit.symm)
  have same := signed.rotated 1 motion _ (frame.member (beta,label) inside)
  rw [canonical _ inside] at same
  change normal (act 1 motion (meridianPoint (baseAxis size) (physical beta label))) =
    act 1 motion (meridianPoint (baseAxis size) (compactNormal physical beta label)) at same
  have moved (sample : Vec 4) : act 1 motion (meridianPoint (baseAxis size) sample) = meridianPoint vector sample := by
    rw [FoldedOrbitSymmetries.act_meridian,effect,FoldedOrbitSymmetries.act_identity]
  simpa only [moved] using same

end Cartan.FoldedGateChamberOrientation
