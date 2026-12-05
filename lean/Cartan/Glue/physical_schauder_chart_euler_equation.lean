import Cartan.Spec.physical_schauder_chart_euler_equation
import Cartan.Spec.short_signed_area_variation_calibration
import Cartan.Spec.short_graph_variation_signed_projection
import Cartan.Spec.schauder_patch_compact_test_lift
import Cartan.Spec.schauder_tube_density_regular
import Cartan.Spec.schauder_patch_area_variation_formula
import Cartan.Spec.schauder_patch_weak_to_chart_equation

namespace Cartan.Glue

open PhysicalSchauderAtlas PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderVariation

theorem physical_schauder_chart_euler_equation :
    Cartan.Spec.short_signed_area_variation_calibration →
    Cartan.Spec.short_graph_variation_signed_projection →
    Cartan.Spec.schauder_patch_compact_test_lift →
    Cartan.Spec.schauder_tube_density_regular →
    Cartan.Spec.schauder_patch_area_variation_formula →
    Cartan.Spec.schauder_patch_weak_to_chart_equation →
    Cartan.Spec.physical_schauder_chart_euler_equation := by
  intro calibrate project lift densityRegular localize weakToClassical
  intro k center normal dimension tube bounds patch time height solves gate
  have small : inTube k center height := by
    intro point member
    linarith [gate.1 point member]
  have zeroSmall : inTube k center 0 := by
    intro point member
    norm_num
  have zeroSigned : SignedC2 k center 0 := ⟨contDiff_const, by intros; rfl, by intros; simp⟩
  have nested : ball (k + 4) 2 ⊆ ball (k + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have chartMem (point : Vec (k + 4)) (member : point ∈ ball (k + 4) 2) :
      patch.chart point ∈ centerSet k center := by
    obtain ⟨region, _, image⟩ := patch.image
    have inImage : patch.chart point ∈ patch.chart '' ball (k + 4) 3 := ⟨point, nested member, rfl⟩
    exact (image ▸ inImage).1
  have regular := densityRegular k center normal tube patch
  obtain ⟨factor, positive, compareAreas⟩ := calibrate k center normal dimension tube bounds
  apply weakToClassical (k + 4) (k + 6) patch.chart normal time (height ∘ patch.chart)
    (ball (k + 4) 2) Metric.isOpen_ball regular
    (solves.1.regular.comp_contDiffOn ((patch.regular.of_le (by decide)).mono nested))
    (fun point member => small _ (chartMem point member))
  intro test testRegular compact inside
  obtain ⟨extension, extRegular, lifted⟩ := lift _ _ _ patch test testRegular compact inside
  obtain ⟨projected, signed, same⟩ := project k center normal tube extension extRegular
  rw [localize k center normal tube patch regular time height solves.1.regular small test extension
    testRegular compact inside extRegular lifted, same height solves.1 small, same 0 zeroSigned zeroSmall,
    sub_eq_zero]
  apply mul_left_cancel₀ positive.ne'
  calc
    _ = firstArea k center height projected := (compareAreas height solves.1 small projected signed).symm
    _ = (1 - (time : ℝ)) * firstArea k center 0 projected := (solves.2 projected signed).deriv
    _ = _ := by rw [compareAreas 0 zeroSigned zeroSmall projected signed]; ring

end Cartan.Glue
