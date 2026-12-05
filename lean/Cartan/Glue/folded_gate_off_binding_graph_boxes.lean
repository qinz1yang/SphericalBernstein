import Cartan.Spec.folded_gate_off_binding_graph_boxes
import Cartan.Spec.folded_off_binding_foot_profiles
import Cartan.Spec.folded_off_binding_orbit_incidence
import Cartan.Spec.folded_off_binding_ray_band_closed
import Cartan.Spec.folded_off_binding_ray_foot_chart
import Cartan.Spec.sphere_box_lipschitz_graph_regular
import Cartan.Spec.sphere_box_common_window
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates

namespace Cartan.Glue

open Set Metric Filter FoldedGateSheetLimits OffBindingRayFeet

theorem folded_gate_off_binding_graph_boxes :
    Cartan.Spec.folded_off_binding_foot_profiles →
    Cartan.Spec.folded_off_binding_orbit_incidence →
    Cartan.Spec.folded_off_binding_ray_band_closed →
    Cartan.Spec.folded_off_binding_ray_foot_chart →
    Cartan.Spec.sphere_box_lipschitz_graph_regular →
    Cartan.Spec.sphere_box_common_window →
    Cartan.Spec.folded_gate_off_binding_graph_boxes := by
  classical
  intro extend incidence closedBand chart regular present moving dim large param tube rows caps
    sectionMap buffer force modulus states limit members converge point member offBinding
  have dimPos : 1 < dim := by omega
  have positive : 0 < param := by
    have realDim : (1 : ℝ) < (dim : ℝ) := by exact_mod_cast dimPos
    exact div_pos (by norm_num) (sub_pos.mpr realDim)
  obtain ⟨ray, forward⟩ := Proof.folded_doubled_forward_orbit_rays moving param positive tube rows caps buffer
  obtain ⟨reader⟩ := Proof.folded_doubled_inverse_ray_coordinates moving param positive tube rows caps buffer ray forward
  have witnesses (index : ℕ) : ∃ map height,
      SharpContinuation.Solution dim sectionMap force (states index).1 map height ∧
      SharpContinuation.ClosedJet param sectionMap height ∧ range map = ((states index).2 : Set _) := members index
  choose maps raw solutions jets images using witnesses
  obtain ⟨profiles, profile, uniform⟩ := extend dim dimPos raw (fun index => (jets index).1) (by
    intro top topPos
    obtain ⟨constant, controls⟩ := modulus top topPos
    exact ⟨constant, fun index => controls _ (states index).1.property _ _ (solutions index) (jets index)⟩)
  have onState (index : ℕ) := incidence moving dim large tube rows caps buffer ray forward reader
    (raw index) (profiles index) (profile index)
  have same (index : ℕ) : SharpContinuation.graphRange dim sectionMap (raw index) =
      ((states index).2 : Set _) := (solutions index).image.symm.trans (images index)
  have carried (index : ℕ) : ((states index).2 : Set _) ⊆ band dim ray ∪ binding dim := by
    rw [← same index]
    exact (onState index).1
  have closed := TopologicalSpace.Compacts.isClosed_subsets_of_isClosed (closedBand dim ray forward.smooth.continuousOn)
  have containment : (limit.2 : Set _) ⊆ band dim ray ∪ binding dim :=
    closed.mem_of_tendsto (continuous_snd.continuousAt.tendsto.comp converge)
      (.of_forall carried)
  obtain ⟨anchor, amplitude, inside, bounded, atPoint⟩ := (containment member).resolve_right offBinding
  obtain ⟨box, feet, cutoff, baseBound, center, cutoffNonneg, cutoffLt, mapsDisk, feetLip, places⟩ :=
    chart dim dimPos.le param sectionMap ray forward reader anchor inside
  obtain ⟨profileBound, profilesLip⟩ := uniform cutoff cutoffNonneg cutoffLt
  let heights := fun index => profiles index ∘ feet
  have threeFour : ball (0 : Vec (dim + 4)) 3 ⊆ ball 0 4 := ball_subset_ball (by norm_num)
  have graphs (index : ℕ) : box.GraphOn (states index).2 (heights index) ((profileBound * baseBound : NNReal) : ℝ) := by
    apply regular dim box (states index).2 (heights index) (profileBound * baseBound)
      ⟨maps index, (solutions index).embedding, images index⟩ ((profilesLip index).comp feetLip mapsDisk)
    · exact fun base here => (profile index).value _ (lt_of_le_of_lt (mapsDisk here) cutoffLt)
    · intro base here amp inBand
      rw [places base (threeFour here) amp inBand, ← same index]
      exact (onState index).2 _ (lt_of_le_of_lt (mapsDisk here) cutoffLt) amp inBand
  obtain ⟨window, coversCenter, presents⟩ := present dim box
  have zeroIn : (0 : Vec (dim + 4)) ∈ ball 0 4 := mem_ball_self (by norm_num)
  have inTube : amplitude ∈ Ioo (-2 : ℝ) 2 := by
    obtain ⟨lower, upper⟩ := abs_le.mp bounded
    constructor <;> linarith
  have located := places 0 zeroIn amplitude inTube
  rw [center, atPoint] at located
  exact ⟨box, window, heights, _, located ▸ coversCenter amplitude bounded,
    fun index => ⟨graphs index, presents _ _ _ (graphs index)⟩⟩

end Cartan.Glue
