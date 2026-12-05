import Cartan.Lib.PhysicalDistanceJetVariation
import Cartan.Spec.cartan_physical_distance_gate_jet_limit

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalDistanceGateLimit

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalDistanceSectionJet PhysicalDistanceJetVariation

theorem signed_gate_limit {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {heights : ℕ → Height dim} {height : Height dim} (signed : ∀ index, SignedC2 dim center (heights index))
    (regular : ContDiff ℝ 2 height) (gate : ∀ index, Gate dim center (heights index) (1 / 2000))
    (onCenter : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center),
      Tendsto (fun index => heights index point) atTop (𝓝 (height point)))
    (jets : ∀ pair ∈ chamber, Tendsto (fun index => heightJet dim center (heights index) pair) atTop
      (𝓝 (heightJet dim center height pair))) : SignedC2 dim center height ∧ Gate dim center height (1 / 2000) := by
  have shorter : ∀ point ∈ Round.inSpace (PhysicalSignedTube.surface dim center), 160 * |height point| ≤ 1 / 2000 := by
    intro point member
    exact le_of_tendsto (tendsto_const_nhds.mul (onCenter point member).abs) (.of_forall fun index => (gate index).1 point member)
  have inside := inside_of_height_bound tube shorter
  refine ⟨⟨regular, ?_, ?_⟩, shorter, ?_⟩
  · intro rotation orthogonal point member
    have moved : act rotation orthogonal point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
      change _ ∈ Subtype.val '' PhysicalSignedTube.surface dim center
      rw [← tube.invariantImage rotation orthogonal]
      exact mem_image_of_mem _ member
    exact tendsto_nhds_unique_of_forall (onCenter _ moved) (onCenter _ member)
      (fun index => (signed index).rotated rotation orthogonal point member)
  · intro point member
    have moved : reflection dim point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) := by
      obtain ⟨foot, hfoot, rfl⟩ := member
      refine ⟨sigma foot, ?_, rfl⟩
      rw [← tube.reflectedImage]
      exact mem_image_of_mem _ hfoot
    exact tendsto_nhds_unique_of_forall (onCenter _ moved) (onCenter _ member).neg
      (fun index => (signed index).reflected point member)
  · intro beta label member
    let pair := (beta, label)
    have stateConv : Tendsto (fun index => stateAt dim center (heights index) pair) atTop (𝓝 (stateAt dim center height pair)) :=
      tendsto_const_nhds.prodMk_nhds (jets pair member)
    have pos := PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds regular (pair := pair) member (inside pair member)
    rw [metric_eq tube regular member] at pos
    rw [square_eq tube regular (pair := pair) member]
    apply le_of_tendsto ((square_continuousAt pos.det_pos.ne').tendsto.comp stateConv)
    exact .of_forall fun index => (square_eq tube (signed index).regular (pair := pair) member).symm.trans_le ((gate index).2 beta label member)

def pullJet {dim : ℕ} (value : ℝ × (Vec dim →L[ℝ] ℝ)) (chart : (ℝ × ℝ) →L[ℝ] Vec dim) : Jet ℝ :=
  (value.1, fun index => value.2 (chart (PhysicalChamberJets.axis index)))

theorem continuous_pullJet (dim : ℕ) : Continuous (fun pair : (ℝ × (Vec dim →L[ℝ] ℝ)) × ((ℝ × ℝ) →L[ℝ] Vec dim) =>
    pullJet pair.1 pair.2) := by
  apply continuous_fst.fst.prodMk
  exact continuous_pi fun index => continuous_fst.snd.clm_apply (continuous_snd.clm_apply continuous_const)

theorem pullJet_ofHeight {dim : ℕ} {height : Height dim} (regular : ContDiff ℝ 2 height)
    {sample : ℝ × ℝ → Vec (dim + 6)} {pair : ℝ × ℝ} (sampleReg : DifferentiableAt ℝ sample pair) :
    pullJet (PhysicalDistanceJetFields.ofHeight height regular (sample pair)) (fderiv ℝ sample pair) = jetAt (height ∘ sample) pair := by
  refine Prod.ext ?_ ?_
  · rfl
  funext index
  change _ = fderiv ℝ (height ∘ sample) pair (PhysicalChamberJets.axis index)
  rw [fderiv_comp pair (regular.differentiable (by decide) _) sampleReg]
  rfl

theorem gate_jet_limit : Cartan.Spec.cartan_physical_distance_gate_jet_limit := by
  intro dim center normal dimension tube bounds heights height signed regular gate conv
  have : NeZero dim := ⟨by omega⟩
  have values (point : Vec (dim + 6)) : Tendsto (fun index => PhysicalDistanceJetFields.ofHeight (heights index)
      (signed index).regular point) atTop (𝓝 (PhysicalDistanceJetFields.ofHeight height regular point)) :=
    ((continuous_eval_const point).tendsto _).comp conv
  apply signed_gate_limit tube bounds signed regular gate (fun point _ => (continuous_fst.tendsto _).comp (values point))
  intro pair member
  let sample := Polar.sectionPoint dim ∘ Function.uncurry (physicalPoint center)
  have sampleReg : DifferentiableAt ℝ sample pair := ((Polar.contDiff_sectionPoint dim).differentiable (by decide) _).comp pair
    ((PhysicalSectionRealization.section_contDiffAt tube member).differentiableAt (by decide))
  have tend := ((continuous_pullJet (dim + 6)).tendsto _).comp ((values (sample pair)).prodMk_nhds
    (tendsto_const_nhds (x := fderiv ℝ sample pair)))
  have eqn (field : Height dim) (reg : ContDiff ℝ 2 field) :
      pullJet (PhysicalDistanceJetFields.ofHeight field reg (sample pair)) (fderiv ℝ sample pair) = heightJet dim center field pair :=
    pullJet_ofHeight reg sampleReg
  change Tendsto (fun index => pullJet (PhysicalDistanceJetFields.ofHeight (heights index) (signed index).regular (sample pair))
    (fderiv ℝ sample pair)) atTop (𝓝 (pullJet (PhysicalDistanceJetFields.ofHeight height regular (sample pair)) (fderiv ℝ sample pair))) at tend
  simpa only [eqn] using tend

end Cartan.PhysicalDistanceGateLimit
