import Cartan.Lib.FoldedShortAngularCover
import Cartan.Lib.FoldedGateChamberOrientation

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.FoldedSheetAngularFrame

open Round Folded SharpContinuation FoldedCenterPreparation FoldedGateChamberOrientation

attribute [local irreducible] roundSection physicalAngularGraph meridianPoint compactNormal

theorem of_presentation {size : ℕ} {moving : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube moving (parameter (size+1)))
    (rowsReg : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {surface : Set (Sphere (size+1+5))} {height : Field ℝ}
    (pres : FoldedShortAngularCover.Presentation (size+1) (roundSection moving rows) surface height) :
    PrincipalFrame size (physicalAngularGraph (parameter (size+1)) (roundSection moving rows) height) (inSpace surface) := by
  let physical := physicalAngularGraph (parameter (size+1)) (roundSection moving rows) height
  have bound (clock label : ℝ) (hit : label ∈ labels) : |height clock label| ≤ 1/2^18 :=
    (pres.jet.1 clock label hit).trans (by norm_num)
  have regular := FoldedEndpointPrincipalMeridian.regular positive tube rowsReg buffer pres.smoothHeight bound
  have immersed {site : ℝ × ℝ} (hit : site ∈ chamber) :=
    FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsReg buffer pres.smoothHeight bound (site := site) hit
  have contains (site : ℝ × ℝ) (inside : interior site.1 site.2) :
      FoldedEndpointOrbitTangents.ContainsOrbit (inSpace surface) (uncurry physical site) := by
    intro vector unit rotation
    have length := (FoldedGraphTargets.target_norm rotation vector unit (physical site.1 site.2)).trans (regular _ _ inside).2.1
    let point : Sphere (size+1+5) := ⟨_,mem_sphere_zero_iff_norm.mpr length⟩
    refine ⟨point,pres.image ▸ subset_closure ?_,rfl⟩
    exact ⟨site.1,inside.1,site.2,⟨by linarith [inside.2.1,Real.pi_pos],inside.2.2.le⟩,vector,unit,rotation,rfl⟩
  refine ⟨fun _ hit => (immersed hit).1,?_,?_⟩
  · intro site hit
    change meridianPoint (baseAxis size) (uncurry physical site) ∈ inSpace surface
    simpa only [FoldedOrbitSymmetries.act_identity] using contains site hit (baseAxis size) (baseAxis_unit size) 1
  · intro site hit patch here
    have sample := regular _ _ hit
    have near : chamber ∈ 𝓝 site := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hit
    exact FoldedPrincipalMeridianMean.trace (physical := physical) hit ((immersed hit).1.of_le (by simp)) (immersed hit).2
      (by filter_upwards [near] with arg inside; exact (regular arg.1 arg.2 inside).2.1) sample.2.2.2.1 sample.2.2.2.2 contains here

end Cartan.FoldedSheetAngularFrame
