import Cartan.Spec.cartan_folded_binding_disk_trace_extension
import Cartan.Spec.cartan_binding_angle_cartesian_germ
import Cartan.Spec.cartan_binding_signed_disk_parametrization
import Cartan.Spec.cartan_binding_disk_inverse_graph
import Cartan.Spec.cartan_binding_weyl_graph_trace
import Cartan.Spec.cartan_binding_oriented_graph_trace_change
import Cartan.Spec.cartan_binding_signed_weyl_cutoff

namespace Cartan.Glue

theorem cartan_folded_binding_disk_trace_extension :
    Cartan.Spec.cartan_binding_angle_cartesian_germ →
    Cartan.Spec.cartan_binding_signed_disk_parametrization →
    Cartan.Spec.cartan_binding_disk_inverse_graph →
    Cartan.Spec.cartan_binding_weyl_graph_trace →
    Cartan.Spec.cartan_binding_oriented_graph_trace_change →
    Cartan.Spec.cartan_binding_signed_weyl_cutoff →
    Cartan.Spec.cartan_folded_binding_disk_trace_extension := by
  intro angles charts graphs traces change extend data dim param dimBound paramPos rows capRows
  let physical := Folded.dilatedSection param (Folded.roundSection data rows)
  obtain ⟨angleRadius, anglePos, angle, signedAngle, firstJet, represents⟩ := angles data param rows capRows
  obtain ⟨chart, disk⟩ := charts data rows param paramPos angleRadius anglePos angle signedAngle firstJet represents
  obtain ⟨graphRadius, graphPos, height, signedHeight, samples⟩ :=
    graphs physical (Real.sqrt param) (Real.sqrt_pos.mpr paramPos) chart disk
  obtain ⟨traceRadius, tracePos, traceField, signedTrace, traceEq⟩ := traces dim graphRadius graphPos height signedHeight
  obtain ⟨core, signedCore, coreRadius, corePos, coreEq⟩ := extend dim (by omega) traceRadius tracePos traceField signedTrace
  obtain ⟨cap, capPos, fits⟩ := samples (min traceRadius coreRadius) (lt_min tracePos corePos)
  refine ⟨core, signedCore, cap, capPos, ?_⟩
  intro axis unitAxis beta betaMem label labelMem
  obtain ⟨small, regular, sample⟩ := fits beta betaMem label labelMem
  exact (coreEq axis unitAxis (physical beta label) (lt_of_lt_of_le small (min_le_right ..))).trans
    ((traceEq _ (lt_of_lt_of_le small (min_le_left ..)) regular).trans (change dim physical height beta label sample).symm)

end Cartan.Glue
