import Cartan.Spec.folded_gate_transport_sphere_parametrizations
import Cartan.Lib.CompactMovingFiberLift
import Cartan.Lib.IntervalTransportPasting
import Cartan.Lib.FoldedSpherePathTube

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

open FoldedGateImages FoldedSpherePathTube SharpContinuation

private theorem transport_embedding {dim : ℕ} (move : SphereDiffeo dim) {base : SphereMap dim}
    (embedded : Round.Embedding (dim := dim + 4) base) : Round.Embedding (dim := dim + 4) (move ∘ base) :=
  ⟨embedded.isImmersion.comp_diffeomorph move, move.toHomeomorph.isEmbedding.comp embedded.isEmbedding⟩

theorem folded_gate_transport_sphere_parametrizations : Cartan.Spec.folded_gate_transport_sphere_parametrizations := by
  classical
  intro dim gate upgrade realized path initial initialEmbedding initialRange
  let images := fun time : unitInterval => (path time).val.2
  have imageContinuous : Continuous images := continuous_snd.comp (continuous_subtype_val.comp path.continuous)
  let valid := fun time (map : SphereMap dim) => Round.Embedding (dim := dim + 4) map ∧
    range map = (images time : Set _)
  apply IntervalTransportPasting.transport valid initialEmbedding.isEmbedding.continuous ⟨initialEmbedding, initialRange⟩
  intro center
  obtain ⟨region, foot, project, near⟩ := local_projection upgrade realized path center
  obtain ⟨window, within, opened, centerMem⟩ := mem_nhds_iff.mp near
  refine ⟨window, opened, centerMem, ?_⟩
  intro left right order covered seed seedValid
  obtain ⟨seedEmbedding, seedRange⟩ := seedValid
  let clock := fun time : unitInterval => (projIcc left right order time).val
  have clockContinuous : Continuous clock := continuous_subtype_val.comp continuous_projIcc
  have fixedClock (time) (inside : time ∈ Icc left right) : clock time = time :=
    congrArg Subtype.val (projIcc_of_mem order inside)
  have charts (time : unitInterval) : ∃ move : SphereDiffeo dim,
      move '' (images center : Set _) = (images (clock time) : Set _) ∧
      ∀ point ∈ (images center : Set _), move point ∈ region ∧ foot (move point) = point.val :=
    within (covered (projIcc left right order time).property)
  choose move imageMap footMap using charts
  have startingImage : move left '' (images center : Set _) = (images left : Set _) := by
    simpa only [fixedClock left ⟨le_rfl, order⟩] using imageMap left
  let base : SphereMap dim := (move left).symm ∘ seed
  have baseEmbedding := transport_embedding (move left).symm seedEmbedding
  have baseRange : range base = (images center : Set _) := by
    change range ((move left).symm ∘ seed) = _
    rw [range_comp, seedRange, ← startingImage]
    exact (move left).toEquiv.symm_image_image _
  have baseMem (source) : base source ∈ (images center : Set _) := by
    rw [← baseRange]
    exact mem_range_self source
  let family := fun time : unitInterval => (move time) ∘ base
  refine ⟨family, ?_, ?_, ?_⟩
  · refine CompactMovingFiberLift.continuous_of_unique_foot
        (carrier := fun arg : unitInterval × Sphere (dim + 4) => images (clock arg.1))
        (imageContinuous.comp (clockContinuous.comp continuous_fst)) (region := region) ?_ project
        (label := fun arg => (base arg.2).val)
        (continuous_subtype_val.comp (baseEmbedding.isEmbedding.continuous.comp continuous_snd)) ?_
    · intro arg point member
      change point ∈ (images (clock arg.1) : Set _) at member
      rw [← imageMap] at member
      obtain ⟨other, inside, rfl⟩ := member
      exact (footMap arg.1 other inside).1
    · intro arg point
      change move arg.1 (base arg.2) = point ↔ point ∈ (images (clock arg.1) : Set _) ∧ foot point = (base arg.2).val
      rw [← imageMap]
      constructor
      · rintro rfl
        exact ⟨mem_image_of_mem _ (baseMem arg.2), (footMap _ _ (baseMem arg.2)).2⟩
      · rintro ⟨⟨other, inside, rfl⟩, equation⟩
        exact congrArg (move arg.1) (Subtype.ext (equation.symm.trans (footMap _ _ inside).2))
  · funext source
    exact (move left).apply_symm_apply (seed source)
  · intro time inside
    refine ⟨transport_embedding (move time) baseEmbedding, ?_⟩
    change range (move time ∘ base) = _
    rw [range_comp, baseRange, imageMap, fixedClock time inside]

end Cartan.Proof
