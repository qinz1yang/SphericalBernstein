import Cartan.Spec.folded_sharp_cayley_third_test
import Cartan.Lib.FoldedSignedCayleyGramGerm
import Cartan.Lib.CylinderPullbackThirdBound

noncomputable section

open Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open AngularCylinder BindingCayleyColumns CoreSlabOrbitCoordinates FoldedLevelRayCalculus
open FoldedPrescribedChartReadout FoldedSignedCayleyGramGerm CylinderHeightCoordinateTensors

theorem folded_sharp_cayley_third_test : Cartan.Spec.folded_sharp_cayley_third_test := by
  intro param positive sectionMap height graph pres logq label amplitude inside small points metric coord
    spatial rank thirdSize nonneg estimate rotation time timeEq
  obtain ⟨reverse, clockEq⟩ : ∃ reverse : Bool, sign reverse * clock param logq = time := by
    change |time| = clock param logq at timeEq
    by_cases ht : 0 ≤ time
    · exact ⟨false, by simpa [sign, abs_of_nonneg ht] using timeEq.symm⟩
    · exact ⟨true, by rw [← timeEq, abs_of_neg (lt_of_not_ge ht)]; simp [sign]⟩
  let source := signedChart points param rotation reverse false
  have sample := ray_germ positive pres (logq := logq) inside.2 small rotation reverse
  have patch : Patch source graph.distance metric coord := {
    smooth := smooth_chart positive spatial rotation reverse
    unit := sample.mono fun _ h => h.2.1
    regular := sample.mono fun _ h => graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds h.1)
    reads := sample.mono fun _ h => h.2.2
    gram := (spatial.eventually (by simp)).mono fun _ smooth => gram_at positive smooth rotation reverse
    rank := isUnit_iff_ne_zero.mpr rank.det_pos.ne' }
  have result := CylinderPullbackThirdBound.third_bound patch rank nonneg estimate
  have base := base_value sectionMap param rotation reverse logq label amplitude
  change source coord = _ at base
  rwa [base, clockEq] at result

end Cartan.Proof
