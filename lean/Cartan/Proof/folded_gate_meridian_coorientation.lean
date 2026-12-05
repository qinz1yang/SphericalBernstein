import Cartan.Spec.folded_gate_meridian_coorientation
import Cartan.Lib.FoldedGateBindingSymmetries
import Cartan.Lib.FoldedGateChamberOrientation
import Cartan.Lib.FoldedGateSignedTraceExtension

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.Proof

open Folded SharpContinuation Round FoldedGateNormalChart FoldedGateChamberOrientation

attribute [local irreducible] roundSection physicalAngularGraph meridianPoint compactNormal

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem folded_gate_meridian_coorientation : Cartan.Spec.folded_gate_meridian_coorientation := by
  intro moving dim large
  cases dim with
  | zero => omega
  | succ size =>
    intro param tube rows caps sectionMap buffer force signedForce time map height solution jet
    let physical := physicalAngularGraph param sectionMap height
    have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < size+1 by omega)))
    have rowsReg (band) := (caps band).1
    have frame : PrincipalFrame size physical (inSpace (range map)) := solution_frame positive tube rowsReg buffer solution jet
    obtain ⟨initial,initialCont,initialUnit⟩ := RoundSphereNormalCover.sphere_embedding_normal (dim := size+1+4)
      (by omega) map solution.embedding
    let : SimplyConnectedSpace (Sphere (size+1+4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
    have closed := RoundVar.closedSurface_of_embedding _ _ map solution.embedding
    obtain ⟨normal,normalCont,normalUnit,canonical⟩ := choose_canonical frame closed.2.2 initialCont initialUnit
    have signed := FoldedGateBindingSymmetries.signed_surface large solution normalCont normalUnit
    refine ⟨normal,signed,?_,?_⟩
    · exact all_axes frame signed canonical
    · let prescribed := fun point => (1 - (time : ℝ)) * force point
      have tested (beta label : ℝ) (inside : interior beta label) :
          RoundPrescribedPatchTrace.AtPoint (size+1+4) (inSpace (range map)) normal prescribed (meridianPoint (baseAxis size) (physical beta label)) := by
        intro patch here
        have agree := canonical (beta,label) inside
        change normal (meridianPoint (baseAxis size) (physical beta label)) = meridianPoint (baseAxis size) (compactNormal physical beta label) at agree
        rw [agree]
        exact (frame.trace (beta,label) inside patch here).2.trans (solution.trace beta label inside (baseAxis size) (baseAxis_unit size))
      have everywhere := FoldedGateSignedTraceExtension.from_positive (physical := physical) solution.image signed
        (fun _ hb _ hl => FoldedEndpointGraphChart.unit_sample positive tube rowsReg buffer height hb hl)
        (fun _ hb => FoldedEndpointGraphChart.continuous_label positive tube rowsReg buffer solution.continuousHeight hb)
        (FoldedEndpointSignedGraph.graph_reflect moving rows _ solution.odd)
        (prescribed := prescribed) (continuous_const.mul signedForce.1.continuous)
        (fun rotation orthogonal point => congrArg ((1 - (time : ℝ)) * ·) (signedForce.2.1 rotation orthogonal point))
        (fun point => by simp only [prescribed,signedForce.2.2,mul_neg])
        (baseAxis size) (baseAxis_unit size) tested
      refine ⟨?_,?_⟩
      · constructor <;> intros <;> simp
      · intro point patch here
        have atBase : NormalAt patch ((normal ∘ patch.chart) patch.base) := by
          rw [comp_apply,here.1]; exact normalUnit.2 _ _ here
        change graphTrace patch.chart (normal ∘ patch.chart) 0 patch.base = (1 - (time : ℝ)) * force (normalPoint point (normal point) 0)
        rw [RoundPrescribedPatchTrace.graphTrace_zero atBase, comp_apply,here.1]
        simpa only [normalPoint, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using everywhere point patch here

end Cartan.Proof
