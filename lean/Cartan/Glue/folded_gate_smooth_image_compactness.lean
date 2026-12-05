import Cartan.Spec.folded_gate_smooth_image_compactness
import Cartan.Spec.folded_gate_off_binding_sheet_bounds
import Cartan.Spec.folded_gate_binding_sheet_bounds
import Cartan.Spec.compact_sheets_diagonal_extraction
import Cartan.Spec.smooth_sheet_limit_sphere_parametrization
import Cartan.Spec.folded_gate_smooth_limit_height
import Cartan.Spec.smooth_sheet_limit_ambient_offsets
import Cartan.Proof.cartan_folded_smoothed_slice_buffer

namespace Cartan.Glue

open Filter Topology Set Folded SharpContinuation FoldedGateImages FoldedCenterPreparation
open FoldedGateSheetLimits

theorem folded_gate_smooth_image_compactness :
    Spec.folded_gate_off_binding_sheet_bounds → Spec.folded_gate_binding_sheet_bounds →
    Spec.compact_sheets_diagonal_extraction → Spec.smooth_sheet_limit_sphere_parametrization →
    Spec.folded_gate_smooth_limit_height → Spec.smooth_sheet_limit_ambient_offsets →
    Spec.folded_gate_smooth_image_compactness := by
  intro away bindingBounds extractCharts inheritSphere recoverHeight normalOffsets moving dim dimension
  dsimp only
  intro tube cylinder
  obtain ⟨cutoff, positive, stabilize⟩ := Proof.cartan_folded_smoothed_slice_buffer moving dim dimension tube
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready
  let sectionMap := roundSection moving rows
  let gate := imageGate dim sectionMap force
  have buffer : SectionBuffer sectionMap := stabilize rows
    (fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩) (fun band => (ready.1 band).2.2)
  have off := away moving dim rows force cutoff dimension tube cylinder ready buffer
  have onBinding := bindingBounds moving dim rows force cutoff dimension tube cylinder ready buffer
  have heightAt := recoverHeight moving dim rows force cutoff dimension tube cylinder ready buffer
  have sphereOf {state : State dim} (member : state ∈ gate) : SphereImage dim (state.2 : Set _) := by
    obtain ⟨map, height, solution, _, image⟩ := member
    exact ⟨map, solution.embedding, image⟩
  have extract (states : ℕ → State dim) (limit : State dim) (members : ∀ index, states index ∈ gate)
      (converges : Tendsto states atTop (𝓝 limit)) : ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
        SmoothSheetLimit (fun index => (states (subseq index)).2) limit.2 := by
    apply extractCharts dim (fun index => (states index).2) limit.2
      ((continuous_snd.tendsto limit).comp converges)
    intro point member
    by_cases atBinding : point ∈ binding dim
    · exact onBinding states limit members converges point member atBinding
    · exact off states limit members converges point member atBinding
  change IsCompact gate ∧ SmoothUpgrade dim gate
  constructor
  · apply IsClosed.isCompact
    apply IsSeqClosed.isClosed
    intro states limit members converges
    obtain ⟨subseq, increasing, smooth⟩ := extract states limit members converges
    have sphere := inheritSphere dim _ limit.2 (fun index => sphereOf (members (subseq index))) smooth
    obtain ⟨map, embedding, image⟩ := sphere
    have times := (continuous_fst.tendsto limit).comp (converges.comp increasing.tendsto_atTop)
    obtain ⟨height, solution, bounds⟩ := heightAt (states ∘ subseq) limit
      (fun index => members (subseq index)) times smooth map embedding image
    exact ⟨map, height, solution, bounds, image⟩
  · intro sequence limit converges
    obtain ⟨subseq, increasing, smooth⟩ := extract (fun index => (sequence index).val) limit.val
      (fun index => (sequence index).property) ((continuous_subtype_val.tendsto limit).comp converges)
    obtain ⟨normal, offset, unit, regular, images, jets⟩ :=
      normalOffsets dim _ limit.val.2 (sphereOf limit.property) smooth
    exact ⟨subseq, normal, offset, increasing, unit, regular, images, jets⟩

end Cartan.Glue
