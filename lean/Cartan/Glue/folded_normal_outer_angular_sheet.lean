import Cartan.Spec.folded_normal_outer_angular_sheet
import Cartan.Spec.folded_outer_base_ray_transversality
import Cartan.Spec.folded_outer_buffered_ray_selection
import Cartan.Spec.folded_outer_implicit_root_first_jet
import Cartan.Spec.folded_outer_scaled_jet_gate_transfer
import Cartan.Spec.folded_outer_buffered_orbit_coverage
import Cartan.Spec.folded_outer_orbit_readout_descent

namespace Cartan.Glue

theorem folded_normal_outer_angular_sheet :
    Cartan.Spec.folded_outer_base_ray_transversality →
    Cartan.Spec.folded_outer_buffered_ray_selection →
    Cartan.Spec.folded_outer_implicit_root_first_jet →
    Cartan.Spec.folded_outer_scaled_jet_gate_transfer →
    Cartan.Spec.folded_outer_buffered_orbit_coverage →
    Cartan.Spec.folded_outer_orbit_readout_descent →
    Cartan.Spec.folded_normal_outer_angular_sheet := by
  intro transversality selection regularity transfer coverage descent
  intro moving dim dimBound param tube rows cap sectionMap buffer base height normal present improved signed cut cutPos
  have transverse := transversality moving dim dimBound tube rows cap buffer base height normal present signed cut cutPos
  obtain ⟨tolerance, tolerancePos, gateAt⟩ :=
    transfer moving dim dimBound tube rows cap buffer height improved cut cutPos
  obtain ⟨width, widthPos, regularAt⟩ := regularity moving dim dimBound tube rows cap buffer base height normal
    present signed cut cutPos transverse tolerance tolerancePos
  obtain ⟨selectionRadius, selectionPos, selectAt⟩ := selection moving dim dimBound tube rows cap buffer
    base height normal present signed cut cutPos transverse (min tolerance width) (lt_min tolerancePos widthPos)
  obtain ⟨coverRadius, coverPos, coverAt⟩ :=
    coverage moving dim dimBound tube rows cap buffer base height normal present signed cut cutPos
  refine ⟨min selectionRadius (min width coverRadius), lt_min selectionPos (lt_min widthPos coverPos), ?_⟩
  intro offset smooth small image symmetries
  obtain ⟨angle, reads, close⟩ := selectAt offset smooth (small.mono le_rfl (min_le_left ..)) symmetries.1
  obtain ⟨continuous, chamber, firstClose⟩ := regularAt offset smooth
    (small.mono le_rfl ((min_le_right ..).trans (min_le_left ..))) symmetries.1 angle reads
    (fun logq inside label valid => (close logq inside label valid).trans (min_le_right ..))
  obtain ⟨size, slope⟩ := gateAt angle
    (fun logq inside label valid => (close logq inside label valid).trans (min_le_left ..)) firstClose
  obtain ⟨closed, covered⟩ := coverAt offset smooth (small.mono le_rfl ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨imageEq, odd⟩ := descent moving dim dimBound tube rows cap buffer image cut cutPos angle
    closed symmetries covered reads
  exact ⟨angle, imageEq, continuous, chamber, odd, size, slope⟩

end Cartan.Glue
