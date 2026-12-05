import Cartan.Spec.folded_closed_gate_prescribed_branch
import Cartan.Spec.folded_gate_zero_graph_seed
import Cartan.Spec.folded_gate_bounded_signed_jacobi
import Cartan.Spec.folded_gate_smooth_image_compactness
import Cartan.Spec.folded_gate_local_time_homeomorphism
import Cartan.Spec.folded_gate_transport_sphere_parametrizations

namespace Cartan.Glue

open Set SharpContinuation FoldedGateImages

theorem folded_closed_gate_prescribed_branch :
    Spec.folded_gate_zero_graph_seed →
    Spec.folded_gate_bounded_signed_jacobi →
    Spec.folded_gate_smooth_image_compactness →
    Spec.folded_gate_local_time_homeomorphism →
    Spec.folded_gate_transport_sphere_parametrizations →
    Spec.folded_closed_gate_prescribed_branch := by
  classical
  intro seed kernel compactness charts transport moving dim dimension
  dsimp only
  intro tube cylinder
  have common := (seed moving dim dimension tube).and
    ((kernel moving dim dimension tube cylinder).and
    ((compactness moving dim dimension tube cylinder).and (charts moving dim dimension tube cylinder)))
  obtain ⟨cutoff, positive, atRows⟩ := common
  refine ⟨cutoff, positive, ?_⟩
  intro rows force prepared hessian volume improved
  obtain ⟨⟨initial, initialSol, initialJet, initialImage⟩, kernelAt, ⟨compactGate, upgrade⟩,
    chartsAt⟩ := atRows rows force prepared
  let sectionMap := Folded.roundSection moving rows
  let gate := imageGate dim sectionMap force
  let projection : gate → unitInterval := fun point => point.val.1
  let surface : Surface dim := ⟨range initial, isCompact_range initialSol.embedding.isEmbedding.continuous⟩
  let start : gate := ⟨(0, surface), initial, 0, initialSol, initialJet, rfl⟩
  letI : CompactSpace gate := isCompact_iff_compactSpace.mp compactGate
  have localCharts : IsLocalHomeomorph projection := chartsAt upgrade (kernelAt hessian volume) improved
  have cover := isLocalHomeomorph_iff_isCoveringMap.mp localCharts
  obtain ⟨path, pathTime, pathStart⟩ := cover.exists_path_lifts (ContinuousMap.id unitInterval) start rfl
  have embeds (point : gate) : ∃ map : SphereMap dim,
      Round.Embedding (dim := dim + 4) map ∧ range map = (point.val.2 : Set _) := by
    obtain ⟨map, height, solution, _, image⟩ := point.property
    exact ⟨map, solution.embedding, image⟩
  obtain ⟨maps, joint, mapsStart, mapsAt⟩ := transport dim gate upgrade embeds path initial
    initialSol.embedding (by rw [pathStart]; rfl)
  have witness (time : unitInterval) : ∃ height : Field ℝ, (time = 0 → height = 0) ∧
      Solution dim sectionMap force time (maps time) height ∧ ClosedJet (parameter dim) sectionMap height := by
    by_cases atZero : time = 0
    · subst time
      exact ⟨0, fun _ => rfl, mapsStart.symm ▸ initialSol, initialJet⟩
    · obtain ⟨other, height, solution, jet, image⟩ := (path time).property
      have timeEq : (path time).val.1 = time := congrFun pathTime time
      have sameTime : Solution dim sectionMap force time other height := timeEq ▸ solution
      exact ⟨height, fun eq => (atZero eq).elim,
        { sameTime with embedding := (mapsAt time).1,
                        image := (mapsAt time).2.trans (image.symm.trans sameTime.image) }, jet⟩
  choose heights normalized solutions bounds using witness
  let clip := projIcc (0 : ℝ) 1 zero_le_one
  have clipContinuous : Continuous clip := continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))
  have clipAt (time : unitInterval) : clip time = time := projIcc_of_mem zero_le_one time.property
  refine ⟨fun time => maps (clip time), fun time => heights (clip time), ?_, ?_, ?_, ?_⟩
  · exact (joint.comp ((clipContinuous.comp continuous_fst).prodMk continuous_snd)).continuousOn
  · exact (congrArg (fun time => range (maps time)) (clipAt 0)).trans
      ((congrArg range mapsStart).trans initialImage)
  · intro logq label
    change heights (clip (0 : ℝ)) logq label = 0
    rw [show clip (0 : ℝ) = 0 from clipAt 0, normalized 0 rfl]
    rfl
  · intro time inside
    have clipEq := clipAt (⟨time, inside⟩ : unitInterval)
    change Solution dim sectionMap force time (maps (clip time)) (heights (clip time)) ∧ _
    simpa only [clipEq] using And.intro (solutions ⟨time, inside⟩) (bounds ⟨time, inside⟩)

end Cartan.Glue
