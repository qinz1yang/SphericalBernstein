import Cartan.Spec.folded_oriented_angular_sheet_trace_iff
import Cartan.Lib.FoldedSheetAngularFrame
import Cartan.Lib.FoldedSheetGraphPatch
import Cartan.Lib.FoldedSheetRayProjection
import Cartan.Lib.FoldedSheetSignedMotions
import Cartan.Lib.FoldedSheetTubeReaders
import Cartan.Lib.FoldedGateSignedTraceExtension

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Folded Round SharpContinuation FoldedGateChamberOrientation FoldedGateNormalChart
open FoldedSheetGraphPatch RoundAreaTransport

attribute [local irreducible] roundSection meridianPoint physicalAngularGraph compactNormal

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem folded_oriented_angular_sheet_trace_iff : Cartan.Spec.folded_oriented_angular_sheet_trace_iff := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows caps sectionMap buffer base normal signed width coords offset angle smooth short odd pres rays force signedForce next physical
    let surface := Round.graph base normal offset
    let move := displace normal offset
    let ray := fun point => normalDirection point (normal point) (offset point)
    let prescribed := fun point => (1 - (next : ℝ)) * force point
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    have rowReg (band) := (caps band).1
    have frame : PrincipalFrame size physical (inSpace surface) :=
      FoldedSheetAngularFrame.of_presentation positive tube rowReg buffer pres
    have image : surface = closure (FoldedEndpointOrbitClosure.samples (size+1) physical) := pres.image.symm
    have mirror := FoldedEndpointSignedGraph.graph_reflect moving rows param pres.odd
    obtain ⟨reader⟩ := FoldedSheetTubeReaders.exists_readers signed.closed signed.unit coords smooth
    obtain ⟨closed,connected,patches⟩ := geometry signed.closed signed.connected signed.unit smooth reader.foot
      (fun point member => (reader.identities member (short point member)).1)
      (fun point member => (reader.smooth point member _ (short point member)).1.differentiableAt (by simp))
    have orientedPos (point) (member : point ∈ inSpace base) : 0 < ⟪reader.oriented (move point), ray point⟫_ℝ :=
      (reader.normal_data member (short point member)).2.2.2
    have onGraph : UnitNormal (size+1+4) (inSpace surface) reader.oriented := reader.unit_normal short
    have symmetry : SignedHypersurface (size+1) surface reader.oriented :=
      FoldedSheetSignedMotions.signed_graph signed odd closed connected
        (by change invariant surface; rw [image]; exact FoldedEndpointOrbitClosure.invariant_closure (size+1) physical)
        (by change sigma '' surface = surface; rw [image]; exact FoldedEndpointOrbitClosure.reflection_closure (size+1) physical mirror)
        onGraph orientedPos
    have decompose {target} (member : target ∈ inSpace surface) : ∃ point ∈ inSpace base, move point = target := by
      obtain ⟨spherePoint,belongs,rfl⟩ := member
      exact belongs
    have canonical (site : ℝ × ℝ) (hit : site ∈ chamber) :
        reader.oriented (place size (uncurry physical site)) = place size (uncurry (compactNormal physical) site) := by
      let target := place size (uncurry physical site)
      obtain ⟨point,member,same⟩ := decompose (frame.member site hit)
      obtain ⟨patch,here⟩ := closed.2.2 _ (frame.member site hit)
      apply FoldedSheetRayProjection.unique_positive (ray := ray point) (fun _ hv => RoundVar.norm_of_mem_inSpace hv) here
        (frame.trace site hit patch here).1 (onGraph.2 _ _ here)
      · exact rays site.1 site.2 hit (baseAxis size) (baseAxis_unit size) point member same
      · exact same ▸ orientedPos point member
    have patchTrace (point) (patch : Patch (size+1+4) (size+1+6)) (here : patch.At (inSpace base) point) :
        Round.graphTrace patch.chart (normal ∘ patch.chart) (offset ∘ patch.chart) patch.base =
          mean (lifted patch normal offset).chart patch.base (reader.oriented (move point)) := by
      have member := SphericalPatchMeanPairings.at_mem here
      have radial := (TransverseRayEstimates.frame_inner (RoundVar.norm_of_mem_inSpace member)
        (RoundVar.unitNormal_at signed.closed.2.2 signed.unit member).1 (RoundVar.unitNormal_at signed.closed.2.2 signed.unit member).2
        (offset point)).2
      have correct := FoldedSheetRayProjection.graph_normal (fun _ hv => RoundVar.norm_of_mem_inSpace hv)
        (patches point patch here) (onGraph.2 _ _ (patches point patch here))
        (by simpa only [comp_apply, here.1, displace] using radial)
        (by simpa only [comp_apply, here.1, move, ray, displace] using orientedPos point member)
      exact congrArg (mean (lifted patch normal offset).chart patch.base) correct
    constructor
    · intro meridians
      have tested (beta label : ℝ) (hit : interior beta label) :
          RoundPrescribedPatchTrace.AtPoint (size+1+4) (inSpace surface) reader.oriented prescribed
            (meridianPoint (baseAxis size) (physical beta label)) := by
        intro patch here
        have align := canonical (beta,label) hit
        change reader.oriented (meridianPoint (baseAxis size) (physical beta label)) = _ at align
        rw [align]
        exact (frame.trace (beta,label) hit patch here).2.trans (meridians beta label hit (baseAxis size) (baseAxis_unit size))
      have everywhere := FoldedGateSignedTraceExtension.from_positive (physical := physical) image symmetry
        (fun _ hb _ hl => FoldedEndpointGraphChart.unit_sample positive tube rowReg buffer angle hb hl)
        (fun _ hb => FoldedEndpointGraphChart.continuous_label positive tube rowReg buffer pres.continuousHeight hb)
        mirror (prescribed := prescribed) (continuous_const.mul signedForce.1.continuous)
        (fun rotation orthogonal point => congrArg ((1 - (next : ℝ)) * ·) (signedForce.2.1 rotation orthogonal point))
        (fun point => by simp only [prescribed,signedForce.2.2,mul_neg]) (baseAxis size) (baseAxis_unit size) tested
      exact ⟨odd,fun point patch here => (patchTrace point patch here).trans (everywhere _ _ (patches point patch here))⟩
    · intro equation beta label hit vector unitVector
      let target := meridianPoint (baseAxis size) (physical beta label)
      obtain ⟨point,member,same⟩ := decompose (frame.member (beta,label) hit)
      change move point = target at same
      obtain ⟨patch,here⟩ := signed.closed.2.2 _ member
      have there : (lifted patch normal offset).At (inSpace surface) target := same ▸ patches point patch here
      have merTrace := (frame.trace (beta,label) hit (lifted patch normal offset) there).2
      have atPoint := (patchTrace point patch here).symm.trans (equation.2 point patch here)
      change mean (lifted patch normal offset).chart patch.base (reader.oriented (move point)) = prescribed (move point) at atPoint
      have align : reader.oriented target = place size (compactNormal physical beta label) := canonical (beta,label) hit
      rw [same,align] at atPoint
      have atAxis : (physicalGeometry (size+1) physical beta label).trace = prescribed target := merTrace.symm.trans atPoint
      obtain ⟨orthogonal,effect⟩ := Polar.exists_axial_orthogonal (baseAxis size) vector ((baseAxis_unit size).trans unitVector.symm)
      have forceEq := signedForce.2.1 1 orthogonal target
      change force (act 1 orthogonal (meridianPoint (baseAxis size) (physical beta label))) = force target at forceEq
      rw [FoldedOrbitSymmetries.act_meridian,effect,FoldedOrbitSymmetries.act_identity] at forceEq
      rw [forceEq]
      exact atAxis

end Cartan.Proof
