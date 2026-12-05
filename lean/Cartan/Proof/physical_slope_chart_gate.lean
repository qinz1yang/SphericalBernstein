import Cartan.Spec.physical_slope_chart_gate
import Cartan.Lib.PhysicalSlopeGateMeridian
import Cartan.Lib.PhysicalSlopeSignedBox
import Cartan.Lib.PhysicalSlopeCarrierTransport
import Cartan.Lib.PhysicalSlopeFiniteCharts

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open PhysicalChamberOrbitChords PhysicalChamberForms PhysicalDistanceHomotopy PhysicalChamberJets
open PhysicalSlopeGateMeridian PhysicalSlopeSignedBox PhysicalSlopeCarrierTransport PhysicalSlopeFiniteCharts

set_option maxHeartbeats 1500000 in
theorem physical_slope_chart_gate : Cartan.Spec.physical_slope_chart_gate := by
  intro dim center normal dimension tube bounds count charts _
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨cap, nonnegative, partials⟩ := uniform_weighted_partials dimension tube bounds
  obtain ⟨constant, transport⟩ := section_to_carrier tube (cap := 4 * cap) (by positivity)
  obtain ⟨bound, boundNonneg, chartControl⟩ := finite_chart_control charts constant
  obtain ⟨extension, regular, realizes⟩ := PhysicalSectionRealization.section_extension tube
  refine ⟨bound, boundNonneg, ?_⟩
  intro height signed gate
  let scalar := height ∘ Polar.sectionPoint dim ∘ extension
  have smooth : ContDiff ℝ 1 scalar := (signed.regular.of_le (by norm_num)).comp
    (((Polar.contDiff_sectionPoint dim).of_le (by simp [Round.smoothOrder])).comp (regular.of_le (by norm_num)))
  have sectionEq (site : ℝ × ℝ) (member : site ∈ box) : scalar site = sectionHeight dim center height site.1 site.2 := by
    change height (Polar.sectionPoint dim (extension (site.1, site.2))) = _
    rw [realizes _ member.1 _ member.2]
    rfl
  have odd (site : ℝ × ℝ) (member : site ∈ box) : scalar (site.1, -site.2) = -scalar site := by
    have mirror : (site.1, -site.2) ∈ box := ⟨member.1, ⟨by linarith [member.2.2], by linarith [member.2.1]⟩⟩
    rw [sectionEq _ mirror, sectionEq _ member]
    exact section_height_odd (site := site) tube signed member
  have estimates (site : ℝ × ℝ) (inside : site ∈ chamber) : |fderiv ℝ scalar site (1, 0)| ≤ cap ∧
      |fderiv ℝ scalar site (0, 1)| ≤ cap * Real.sin site.1 := by
    let field := sectionHeight dim center height
    have germ : Function.uncurry field =ᶠ[𝓝 site] scalar := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside] with pair member
      exact (sectionEq pair (PhysicalChamberOrbitSigns.mem_box member)).symm
    have diff := (smooth.differentiable (by norm_num) site).congr_of_eventuallyEq germ
    have result := partials height signed gate site.1 site.2 inside
    change |derivAxis 0 field site.1 site.2| ≤ cap ∧ |derivAxis 1 field site.1 site.2| ≤ _ at result
    rw [axis_eq_fderiv diff, axis_eq_fderiv diff, germ.fderiv_eq] at result
    exact result
  apply chartControl height signed.regular (transport height signed ?_) (1 / 320000)
  · intro point member
    linarith [gate.1 point member]
  · intro first member second other
    rw [← sectionEq _ member, ← sectionEq _ other]
    exact signed_chord_bound smooth nonnegative odd estimates _ member _ other

end Cartan.Proof
