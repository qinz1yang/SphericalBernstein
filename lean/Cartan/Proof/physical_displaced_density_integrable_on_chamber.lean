import Cartan.Spec.physical_displaced_density_integrable_on_chamber
import Cartan.Lib.PhysicalMeridianRayRank
import Cartan.Lib.PhysicalAreaJetDensity

open MeasureTheory

namespace Cartan.Proof

open PhysicalAreaJetDensity PhysicalChamberForms PhysicalChamberNormVariation

theorem physical_displaced_density_integrable_on_chamber :
    Cartan.Spec.physical_displaced_density_integrable_on_chamber := by
  intro dim center normal allowed tube bounds height regular
  letI : NeZero dim := ⟨by omega⟩
  obtain ⟨ray⟩ := PhysicalMeridianRayRank.exists_chamberRay tube bounds
  let field := PhysicalDistanceJetFields.ofHeight height regular
  let part (side : Bool) (site : Site) := ‖weightedBlade ray side (arguments ray field site)‖
  have cont (side : Bool) : Continuous (part side) :=
    ((weightedBlade_smooth ray side).continuous.comp
      ((continuous_arguments ray).comp (continuous_const.prodMk continuous_id))).norm
  have finite : IntegrableOn (part true - part false) chamber :=
    (((cont true).sub (cont false)).continuousOn.integrableOn_compact compact_rectangle).mono_set
      chamber_subset_rectangle
  exact finite.congr_fun (fun _ member => (density_eq ray regular member).symm) measurable_chamber

end Cartan.Proof
