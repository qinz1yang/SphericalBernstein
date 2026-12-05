import Cartan.Lib.PhysicalDistanceJetVariation
import Cartan.Lib.PhysicalDistanceZeroParameter
import Cartan.Spec.cartan_physical_distance_closed_parameter_set

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceParameterLimit

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceSectionJet PhysicalDistanceJetVariation

theorem solves_gate_limit {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {time : ℕ → ℝ} {target : ℝ} {heights : ℕ → Height dim} {height : Height dim}
    (solves : ∀ index, Solves dim center (time index) (heights index))
    (gate : ∀ index, Gate dim center (heights index) (1 / 2000)) (timeConv : Tendsto time atTop (𝓝 target))
    (regular : ContDiff ℝ 2 height)
    (onCenter : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
      Tendsto (fun index => heights index point) atTop (𝓝 (height point)))
    (jets : TendstoUniformlyOn (fun index => heightJet dim center (heights index)) (heightJet dim center height) atTop chamber) :
    Solves dim center target height ∧ Gate dim center height (1 / 2000) := by
  have shorter : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), 160 * |height point| ≤ 1 / 2000 := by
    intro point member
    exact le_of_tendsto (tendsto_const_nhds.mul (onCenter point member).abs) (.of_forall fun index => (gate index).1 point member)
  have inside := inside_of_height_bound tube shorter
  have signed : SignedC2 dim center height := by
    refine ⟨regular, ?_, ?_⟩
    · intro rotation orthogonal point member
      have moved : act rotation orthogonal point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
        change _ ∈ Subtype.val '' PhysicalSignedTube.surface dim center
        rw [← tube.invariantImage rotation orthogonal]
        exact mem_image_of_mem _ member
      exact tendsto_nhds_unique_of_forall (onCenter _ moved) (onCenter _ member)
        (fun index => (solves index).1.rotated rotation orthogonal point member)
    · intro point member
      have moved : reflection dim point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
        obtain ⟨foot, hfoot, rfl⟩ := member
        refine ⟨sigma foot, ?_, rfl⟩
        rw [← tube.reflectedImage]
        exact mem_image_of_mem _ hfoot
      exact tendsto_nhds_unique_of_forall (onCenter _ moved) (onCenter _ member).neg
        (fun index => (solves index).1.reflected point member)
  refine ⟨⟨signed, ?_⟩, shorter, ?_⟩
  · intro test testSigned
    have actual := graphArea_variation tube bounds regular testSigned.regular inside
    apply actual.congr_deriv
    apply tendsto_nhds_unique_of_forall
      (pairing_tendsto tube bounds (fun index => (solves index).1.regular) regular testSigned.regular inside jets)
      ((tendsto_const_nhds.sub timeConv).mul_const (firstArea dim center 0 test))
    intro index
    exact (graphArea_variation tube bounds (solves index).1.regular testSigned.regular (inside_of_height_bound tube (gate index).1)).unique
      ((solves index).2 test testSigned)
  · intro beta label member
    let pair := (beta, label)
    have stateConv : Tendsto (fun index => stateAt dim center (heights index) pair) atTop (𝓝 (stateAt dim center height pair)) :=
      tendsto_const_nhds.prodMk_nhds (jets.tendsto_at member)
    have pos := PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds regular (pair := pair) member (inside pair member)
    rw [metric_eq tube regular member] at pos
    rw [square_eq tube regular (pair := pair) member]
    apply le_of_tendsto ((square_continuousAt pos.det_pos.ne').tendsto.comp stateConv)
    apply Eventually.of_forall
    intro index
    exact (square_eq tube (solves index).1.regular (pair := pair) member).symm.trans_le ((gate index).2 beta label member)

def HeightCompactness (dim : ℕ) (center : PhysicalCenter) : Prop :=
  ∀ (time : ℕ → Icc (0 : ℝ) 1) (target : Icc (0 : ℝ) 1) (heights : ℕ → Height dim),
    Tendsto time atTop (𝓝 target) → (∀ index, Solves dim center (time index) (heights index)) →
    (∀ index, Gate dim center (heights index) (1 / 2000)) →
    ∃ (select : ℕ → ℕ) (height : Height dim), StrictMono select ∧ ContDiff ℝ 2 height ∧
      (∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
        Tendsto (fun index => heights (select index) point) atTop (𝓝 (height point))) ∧
      TendstoUniformlyOn (fun index => heightJet dim center (heights (select index))) (heightJet dim center height) atTop chamber

theorem isClosed_parameters_of_heightCompactness {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) (compact : HeightCompactness dim center) : IsClosed (parameters dim center) := by
  apply isSeqClosed_iff_isClosed.mp
  intro time target members tend
  have witnesses (index : ℕ) : ∃ height, Solves dim center (time index) height ∧ Gate dim center height (1 / 2000) := members index
  choose heights solves gate using witnesses
  obtain ⟨select, height, mono, regular, onCenter, jets⟩ := compact time target heights tend solves gate
  exact ⟨height, solves_gate_limit tube bounds (fun index => solves (select index)) (fun index => gate (select index))
    ((continuous_subtype_val.tendsto target).comp (tend.comp mono.tendsto_atTop)) regular onCenter jets⟩

theorem closed_parameter_set_of_heightCompactness
    (compact : ∀ (dim : ℕ) (center : PhysicalCenter) (normal : Vec (dim + 6) → Vec (dim + 6)),
      (dim = 4 ∨ dim = 6) → PhysicalSignedTube.SignedTube dim center normal → ChamberBounds dim center →
      HeightCompactness dim center) : Cartan.Spec.cartan_physical_distance_closed_parameter_set := by
  intro dim center normal dimension tube bounds
  have : NeZero dim := ⟨by omega⟩
  exact ⟨PhysicalDistanceZeroParameter.zero_mem_parameters tube bounds,
    isClosed_parameters_of_heightCompactness tube bounds (compact dim center normal dimension tube bounds)⟩

end Cartan.PhysicalDistanceParameterLimit
