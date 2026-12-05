import Cartan.Spec.folded_binding_divided_density_regular
import Cartan.Lib.FoldedBindingMeridianGram
import Cartan.Lib.FoldedBindingCenterMass

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open Folded FoldedCenterPreparation FoldedBindingContactGerms FoldedBindingWallFactors FoldedBindingMeridianGram

set_option maxHeartbeats 1000000 in
private theorem density_regular {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {jet : Jet} (valid : jet.1.2 ∈ FoldedSquareTube.labels)
    (height : |jet.2.1| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ 2 (dividedDensity (sectionSlice (roundSection data rows)) param) jet := by
  have weightReg := (FoldedParametricContactDensity.weight_regular positive jet.1.1).comp
    (f := fun arg : Jet => arg.1.1) jet (by fun_prop)
  have gramReg := prepared_gram positive tube cap buffer (jet := jet) valid height
  have gapReg := gapFactor_smooth tube cap buffer (pos := position jet) valid height
  have posReg : ContDiffAt ℝ ∞ position jet := by unfold position; fun_prop
  have regular : ContDiffAt ℝ 2 (areaFactor data rows param) jet :=
    ((weightReg.mul gramReg).mul (gapReg.comp (f := position) jet posReg)).of_le (by simp)
  have germ := divideWall_germ (factor := areaFactor data rows param) (base := jet) (label := fun arg : Jet => arg.1.2)
    (replace := fun arg label => ((arg.1.1, label), arg.2))
    (raw := fun arg label => contactDensity (sectionSlice (roundSection data rows)) param arg.1.1 label
      arg.2.1 arg.2.2.1 arg.2.2.2)
    (fun _ => rfl) (fun _ => by fun_prop)
    (fun arg label => density_factorization data rows param ((arg.1.1, label), arg.2)) regular
  exact regular.congr_of_eventuallyEq germ

theorem folded_binding_divided_density_regular : Cartan.Spec.folded_binding_divided_density_regular := by
  intro data param rows positive tube cap buffer time label angle inLabel inHeight
  have inside : label ∈ Icc (0 : ℝ) wall := ⟨inLabel.1.le, inLabel.2⟩
  have valid := FoldedBarrierFittedRegularity.chamber_mem inside
  have mass := FoldedBindingCenterMass.mass_facts positive tube cap buffer (site := (time, label)) inside
  exact ⟨fun slope => density_regular positive tube cap buffer (jet := ((time, label), angle, slope)) valid inHeight.le,
    mass.1.continuousAt, mass.2⟩

end Cartan.Proof
