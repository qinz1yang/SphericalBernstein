import Cartan.Spec.round_meridian_chamber_calibration_data
import Cartan.Proof.round_meridian_chamber_calibration_data.Geometry
import Cartan.Proof.round_meridian_chamber_calibration_data.Orbits
import Cartan.Proof.round_meridian_chamber_calibration_data.Integral

open Set MeasureTheory

namespace Cartan.Proof

open PhysicalChamberForms PhysicalChamberOrbitChords RoundMeridianCalibration

theorem round_meridian_chamber_calibration_data : Cartan.Spec.round_meridian_chamber_calibration_data := by
  intro dim rows
  refine ⟨regular, disjoint_orbits dim, ?_, ?_⟩
  · apply (integrableOn_congr_fun (g := fun site : ℝ × ℝ => sourceDensity dim site.1 site.2)
      ?_ (measurableSet_Ioo.prod measurableSet_Ioo)).mpr (source_integrable dim)
    intro site member
    exact density dim site.1 site.2 ⟨member.1.1.le, member.1.2.le⟩
  · refine Eq.trans ?_ (source_integral dim rows)
    apply intervalIntegral.integral_congr
    intro beta hb
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hb
    exact intervalIntegral.integral_congr fun label _ => density dim beta label hb

end Cartan.Proof
