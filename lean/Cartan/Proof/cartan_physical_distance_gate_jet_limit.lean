import Cartan.Spec.cartan_physical_distance_gate_jet_limit
import Cartan.Lib.PhysicalDistanceSectionNormal
import Cartan.Lib.PhysicalDistanceCurveJets
import Cartan.Proof.cartan_physical_distance_gate_jet_limit.Quadratic

open Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceJetFields

theorem cartan_physical_distance_gate_jet_limit : Cartan.Spec.cartan_physical_distance_gate_jet_limit := by
  intro dim center normal small tube _ heights height signed regular gates convergence
  let : NeZero dim := ⟨by omega⟩
  have jets (point : Vec (dim + 6)) :
      Tendsto (fun index => (heights index point, fderiv ℝ (heights index) point)) atTop
        (𝓝 (height point, fderiv ℝ height point)) :=
    ((continuous_eval_const (F := JetField (dim + 6)) point).tendsto _).comp convergence
  have values (point : Vec (dim + 6)) : Tendsto (fun index => heights index point) atTop (𝓝 (height point)) :=
    (jets point).fst_nhds
  have heightBound (point) (member : point ∈ Round.inSpace (PhysicalSignedTube.surface dim center)) :
      160 * |height point| ≤ 1 / 2000 :=
    le_of_tendsto' (tendsto_const_nhds.mul (values point).abs) (fun index => (gates index).1 point member)
  refine ⟨⟨regular, ?_, ?_⟩, heightBound, ?_⟩
  · intro rotation orthogonal point member
    exact tendsto_nhds_unique_of_eventuallyEq (values _) (values point)
      (.of_forall fun index => (signed index).rotated rotation orthogonal point member)
  · intro point member
    exact tendsto_nhds_unique_of_eventuallyEq (values _) (values point).neg
      (.of_forall fun index => (signed index).reflected point member)
  · intro beta label member
    obtain ⟨onCenter, normalReg⟩ := PhysicalDistanceSectionNormal.section_data tube member
    have pointReg := PhysicalSectionRealization.section_contDiffAt tube (pair := (beta, label)) member
    have axes := PhysicalDistanceCurveJets.section_axes (pointReg.differentiableAt (by decide))
      (normalReg.differentiableAt (by decide)) (fun index => (signed index).regular) regular jets
    let metric (field : Height dim) := (physicalGeometry dim (displacedSection dim center field) beta label).metric
    let jet (field : Height dim) : Coords 2 := fun axis => derivAxis axis (sectionHeight dim center field) beta label
    let value (field : Height dim) := sectionHeight dim center field beta label
    have metricLim : Tendsto (fun index => metric (heights index)) atTop (𝓝 (metric height)) := by
      apply tendsto_pi_nhds.mpr
      intro row
      apply tendsto_pi_nhds.mpr
      intro col
      exact ((axes row).2).inner ((axes col).2)
    have jetLim : Tendsto (fun index => jet (heights index)) atTop (𝓝 (jet height)) :=
      tendsto_pi_nhds.mpr fun axis => (axes axis).1
    have valLim : Tendsto (fun index => value (heights index)) atTop (𝓝 (value height)) := values _
    have bound : |160 * value height| ≤ 1 / 2000 := by
      simpa only [value, sectionHeight, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 160)] using
        heightBound _ onCenter
    exact PhysicalDistanceGateQuadratic.closed_bound metricLim jetLim
      ((tendsto_const_nhds.mul valLim).pow 2) (sq_le_sq' (abs_le.mp bound).1 (abs_le.mp bound).2)
      (fun index => (gates index).2 beta label member)

end Cartan.Proof
