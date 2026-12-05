import Cartan.Spec.physical_slope_chart_variation
import Cartan.Spec.physical_slope_chamber_area_rate
import Cartan.Spec.physical_slope_character_average_rate
import Cartan.Spec.ball_chart_supported_test_extension
import Cartan.Spec.regular_ray_gram_density_c2
import Cartan.Spec.physical_slope_localized_area_rate
import Cartan.Spec.slope_weak_euler_to_divergence

namespace Cartan.Glue

open PhysicalDistanceHomotopy PhysicalSlopeCharts PhysicalSlopeAreaTesting

theorem physical_slope_chart_variation :
    Cartan.Spec.physical_slope_chamber_area_rate →
    Cartan.Spec.physical_slope_character_average_rate →
    Cartan.Spec.ball_chart_supported_test_extension →
    Cartan.Spec.regular_ray_gram_density_c2 →
    Cartan.Spec.physical_slope_localized_area_rate →
    Cartan.Spec.slope_weak_euler_to_divergence →
    Cartan.Spec.physical_slope_chart_variation := by
  intro calibrate average extend regularize localize euler dim center normal dimension tube bounds
    chart ray time height solves gate
  obtain ⟨factor, factorPos, compareRates⟩ := calibrate dim center normal dimension tube bounds
  have short : ∀ point ∈ Carrier dim center, |height point| < 1 / 1024 := by
    intro point member
    linarith [gate.1 point member]
  have zeroSigned : SignedC2 dim center (0 : Height dim) := ⟨contDiff_const, by simp, by simp⟩
  have zeroShort : ∀ point ∈ Carrier dim center, |(0 : Height dim) point| < 1 / 1024 := by
    intros
    norm_num
  have full (test : Height dim) (testRegular : ContDiff ℝ 2 test) :
      areaRate dim center normal height test = (1 - (time : ℝ)) * areaRate dim center normal 0 test := by
    obtain ⟨projected, signedTest, sameRate⟩ := average dim center normal tube test testRegular
    have equation := (solves.2 projected signedTest).deriv
    change firstArea dim center height projected = _ at equation
    rw [compareRates height solves.1 short projected signedTest,
      compareRates 0 zeroSigned zeroShort projected signedTest] at equation
    rw [sameRate height solves.1 short, sameRate 0 zeroSigned zeroShort]
    apply mul_left_cancel₀ factorPos.ne'
    simpa only [mul_left_comm factor (1 - (time : ℝ))] using equation
  have densityRegular := regularize _ _ _ _ chart.paramRegular ray
  apply euler _ _ _ _ densityRegular time (height ∘ chart.param)
    (solves.1.regular.comp_contDiffOn (chart.paramRegular.of_le (by norm_num)))
  · intro base member
    apply short
    have inRegion : chart.param base ∈ Carrier dim center ∩ chart.region := by
      rw [← chart.image_eq]
      exact ⟨base, member, rfl⟩
    exact inRegion.1
  · intro test testRegular compact supported
    obtain ⟨lift, liftRegular, inside, outside⟩ :=
      extend _ _ _ chart test testRegular compact supported
    have identity := localize dim center normal tube chart ray densityRegular time height
      solves.1.regular short test lift testRegular compact supported liftRegular inside outside
    rw [full lift liftRegular, sub_self] at identity
    have positive : 0 < (PatchHausdorffArea.normalization (dim + 4) : ℝ) :=
      PatchHausdorffArea.normalization_pos _
    exact (mul_eq_zero.mp identity.symm).resolve_left positive.ne'

end Cartan.Glue
