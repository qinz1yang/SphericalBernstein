import Cartan.Spec.folded_gate_binding_reduced_trace_equation
import Cartan.Proof.folded_gate_meridian_coorientation
import Cartan.Lib.BindingDiskEulerTrace
import Cartan.Lib.BindingDiskPatchTrace
import Cartan.Lib.ConnectedPatchNormalSigns
import Cartan.Lib.RoundNormalAreaCoordinates

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Round BindingGateMatrixDisk BindingDiskGraphAlgebra BindingDiskCapCoordinates

theorem folded_gate_binding_reduced_trace_equation : Cartan.Spec.folded_gate_binding_reduced_trace_equation := by
  intro moving dim rows force large param sectionMap tube caps buffer signedForce state gate radius slab height
    radiusPos radiusSmall slabPos slabSmall graph smooth direction unitAxis
  obtain ⟨embedding, meridian, solution, jet, image⟩ := gate
  obtain ⟨normal, signed, _, equation⟩ := folded_gate_meridian_coorientation moving dim large tube rows caps buffer
    force signedForce state.1 embedding meridian solution jet
  rw [image] at signed equation
  let carrier := inSpace (dim := dim + 4) (state.2 : Set _)
  let lift := fun matrix => cap direction matrix (height matrix)
  let upward := fun matrix => up direction matrix (height matrix) (gradient height matrix)
  let domain := ball (0 : Vec 5) radius
  have reg (matrix) (member : matrix ∈ domain) : ContDiffAt ℝ ∞ height matrix :=
    smooth.contDiffAt (isOpen_ball.mem_nhds member)
  have inside (matrix) (member : matrix ∈ domain) := graph_inside graph radiusSmall slabSmall member
  have hit : MapsTo lift domain carrier := fun matrix member =>
    (graph.orbit matrix member _ ((graph.values _ member).trans_lt (by linarith)) direction unitAxis).mpr rfl
  have liftCont : ContinuousOn lift domain := fun matrix member =>
    (cap_cont direction (reg matrix member).continuousAt).continuousWithinAt
  have upCont : ContinuousOn upward domain := fun matrix member =>
    (BindingDiskPatchJets.up_cont direction (reg matrix member) (inside matrix member)).continuousWithinAt
  have sphere : ∀ point ∈ carrier, ‖point‖ = 1 := fun _ member => RoundVar.norm_of_mem_inSpace member
  have normalCont : ContinuousOn normal carrier := RoundAreaTransport.continuousOn_of_chartwise signed.closed.2.2
    sphere signed.unit (fun patch here => (signed.unit.1 _ patch here).continuousAt)
  have unit (matrix) (member : matrix ∈ domain) : ‖normal (lift matrix)‖ = 1 := by
    obtain ⟨patch, here⟩ := signed.closed.2.2 _ (hit member)
    exact (signed.unit.2 _ patch here).1
  have choices (matrix) (member : matrix ∈ domain) : upward matrix = normal (lift matrix) ∨
      upward matrix = -normal (lift matrix) := by
    obtain ⟨patch, here⟩ := signed.closed.2.2 _ (hit member)
    exact RoundPatchNormalLine.unit_unique sphere here (signed.unit.2 _ patch here)
      (BindingDiskPatchJets.patch_jets graph slabPos member (inside matrix member) (reg matrix member) direction here).1
  obtain ⟨sign, signUnit, alignment⟩ : ∃ sign : ℝ, |sign| = 1 ∧
      ∀ matrix ∈ domain, upward matrix = sign • normal (lift matrix) := by
    rcases ConnectedPatchNormalSigns.constant_choice (convex_ball (0 : Vec 5) radius).isPreconnected upCont
        (normalCont.comp liftCont hit) unit choices with same | opposite
    · exact ⟨1, abs_one, fun matrix member => by simpa using same member⟩
    · exact ⟨-1, by norm_num, fun matrix member => by simpa using opposite member⟩
  refine ⟨sign * (1 - (state.1 : ℝ)), ?_, ?_⟩
  · rw [abs_mul, signUnit, one_mul, abs_of_nonneg (sub_nonneg.mpr state.1.property.2)]
  · intro matrix member
    obtain ⟨patch, here⟩ := signed.closed.2.2 _ (hit member)
    have baseNormal : NormalAt patch ((normal ∘ patch.chart) patch.base) := by
      rw [Function.comp_apply, here.1]; exact signed.unit.2 _ patch here
    have prescribed := equation.2 _ patch here
    change Round.graphTrace patch.chart (normal ∘ patch.chart) 0 patch.base =
      (1 - (state.1 : ℝ)) * force (normalPoint (lift matrix) (normal (lift matrix)) 0) at prescribed
    rw [RoundPrescribedPatchTrace.graphTrace_zero baseNormal, Function.comp_apply, here.1] at prescribed
    simp only [normalPoint, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at prescribed
    have traced := BindingDiskPatchTrace.mean_up graph slabPos member (inside matrix member) (reg matrix member) direction here
    change mean patch.chart patch.base (upward matrix) = _ at traced
    rw [alignment matrix member, mean_smul_normal, prescribed] at traced
    have residual := BindingDiskEulerTrace.residual (dim := dim) (by omega) (reg matrix member) (inside matrix member)
    rw [← traced] at residual
    change DivergenceJets.divergence (flux dim) height matrix =
      deriv (fun v => areaDensity dim matrix v (gradient height matrix)) (height matrix) +
        sign * (1 - (state.1 : ℝ)) * volumeWeight dim matrix (height matrix) * force (lift matrix)
    linear_combination residual

end Cartan.Proof
