import Cartan.Lib.SchauderShortGraphMass
import Cartan.Lib.SchauderCompactGraphArea
import Cartan.Lib.SchauderSupportedJetDerivative

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace Cartan.SchauderLocalizedFullArea

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
open PhysicalSignedTube SchauderShortGraphMass SchauderShortGraphPatchGeometry SchauderSupportedJetDerivative

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : SignedTube dim center normal) (patch : Patch (dim + 4) (dim + 6) (centerSet dim center))
  {height extension : Height dim} {test : Vec (dim + 4) → ℝ}

def exteriorArea (height : Height dim) (test : Vec (dim + 4) → ℝ) (normal : Vec (dim + 6) → Vec (dim + 6)) :=
  (μH[((dim + 4 : ℕ) : ℝ)] (displaced normal height '' (centerSet dim center \ patch.chart '' tsupport test))).toReal /
    (PatchHausdorffArea.normalization (dim + 4) : ℝ)

include tube

theorem localized_area (hg : ContDiff ℝ 2 height) (ht : ContDiff ℝ 2 test)
    (compact : HasCompactSupport test) (inside : tsupport test ⊆ ball (dim + 4) 2)
    (liftTest : LiftsTest (centerSet dim center) patch.chart (ball (dim + 4) 2) test extension)
    (step : ℝ) (short : inTube dim center (height + step • extension)) :
    (area (Round.graph (surface dim center) normal (height + step • extension))).toReal /
        (PatchHausdorffArea.normalization (dim + 4) : ℝ) = exteriorArea patch height test normal +
      ∫ point in tsupport test, density patch.chart normal (pathJet (height ∘ patch.chart) test (step, point)) := by
  let support := tsupport test
  let carrier := centerSet dim center
  let basePiece := patch.chart '' support
  let exterior := carrier \ basePiece
  let fixed := displaced normal height '' exterior
  let varied := height + step • extension
  let graph := height ∘ patch.chart
  let trace := graph + step • test
  let moved := Round.graphChart patch.chart (normal ∘ patch.chart) trace
  let normFactor : ℝ := PatchHausdorffArea.normalization (dim + 4)
  have ext3 : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have in3 : support ⊆ ball (dim + 4) 3 := inside.trans ext3
  have sub : basePiece ⊆ carrier := by
    rintro _ ⟨pt, hp, rfl⟩
    exact chart_mem patch (in3 hp)
  have pointEq {point} (hp : point ∈ support) : varied (patch.chart point) = trace point := by
    change height (patch.chart point) + step • extension (patch.chart point) = _
    rw [show extension (patch.chart point) = test point from liftTest.1 (inside hp)]
    rfl
  have onPatch {point} (hp : point ∈ support) : displaced normal varied (patch.chart point) = moved point := by
    change Round.normalPoint _ _ (varied (patch.chart point)) = _
    rw [pointEq hp]
    rfl
  have fixedEq : displaced normal varied '' exterior = fixed := by
    apply image_congr
    intro point hp
    have zeroTest : extension point = 0 := by
      by_cases inPatch : point ∈ patch.chart '' ball (dim + 4) 2
      · obtain ⟨coord, hc, rfl⟩ := inPatch
        have outside : coord ∉ support := fun hs => hp.2 ⟨coord, hs, rfl⟩
        exact (liftTest.1 hc).trans (image_eq_zero_of_notMem_tsupport outside)
      · exact liftTest.2 point hp.1 inPatch
    simp [displaced, varied, zeroTest]
  have movedEq : displaced normal varied '' basePiece = moved '' support := by
    rw [show basePiece = patch.chart '' support from rfl, image_image]
    exact image_congr (fun _ hp => onPatch hp)
  have unionEq : displaced normal varied '' carrier = fixed ∪ moved '' support := by
    rw [← fixedEq, ← movedEq, ← image_union, sdiff_union_of_subset sub]
  have globalInj := displaced_inj tube short
  have disjoint : Disjoint fixed (moved '' support) := by
    rw [← fixedEq, ← movedEq]
    exact (disjoint_sdiff_left : Disjoint exterior basePiece).image globalInj sdiff_subset sub
  obtain ⟨normalReg, rank⟩ := patch_graph_geometry tube patch
  have hc {point} (hp : point ∈ support) : ContDiffAt ℝ 2 patch.chart point :=
    (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (in3 hp))).of_le (by decide)
  have hn {point} (hp : point ∈ support) : ContDiffAt ℝ 2 (normal ∘ patch.chart) point :=
    (normalReg.contDiffAt (Metric.isOpen_ball.mem_nhds (in3 hp))).of_le (by decide)
  have htrace {point} (hp : point ∈ support) : ContDiffAt ℝ 2 trace point :=
    (hg.contDiffAt.comp _ (hc hp)).add (contDiffAt_const.smul ht.contDiffAt)
  have hmoved {point} (hp : point ∈ support) : ContDiffAt ℝ 2 moved point :=
    ((htrace hp).cos.smul (hc hp)).add ((htrace hp).sin.smul (hn hp))
  have movedMeas : MeasurableSet (moved '' support) :=
    (compact.image_of_continuousOn (fun _ hp => (hmoved hp).continuousAt.continuousWithinAt)).measurableSet
  have movedInj : InjOn moved support := by
    intro left hl right hr same
    exact chart_inj patch (in3 hl) (in3 hr) (globalInj (chart_mem patch (in3 hl)) (chart_mem patch (in3 hr))
      ((onPatch hl).trans (same.trans (onPatch hr).symm)))
  have movedRank (point) (hp : point ∈ support) : Function.Injective (fderiv ℝ moved point) :=
    rank trace point (in3 hp) ((htrace hp).differentiableAt (by decide))
      (pointEq hp ▸ short (patch.chart point) (chart_mem patch (in3 hp)))
  have areaMoved := SchauderCompactGraphArea.compact_graph_mass (chart := patch.chart) (normal := normal)
    (graph := trace) compact (fun _ hp => (hc hp).of_le (by decide)) (fun _ hp => (hn hp).of_le (by decide))
    (fun _ hp => (htrace hp).of_le (by decide)) movedRank movedInj
  have agree : (∫ point in support, density patch.chart normal (DivergenceJets.firstJet trace point)) =
      ∫ point in support, density patch.chart normal (pathJet graph test (step, point)) := by
    apply setIntegral_congr_fun compact.measurableSet
    intro point hp
    exact congrArg (density patch.chart normal) (firstJet_add_line ((hg.contDiffAt.comp _ (hc hp)).differentiableAt
      (by decide)) (ht.differentiable (by decide) point) step)
  have fixedFin : μH[((dim + 4 : ℕ) : ℝ)] fixed ≠ ⊤ :=
    ((measure_mono (image_mono (sdiff_subset : exterior ⊆ carrier))).trans_lt (mass_finite tube hg)).ne
  have npos : 0 < normFactor := NNReal.coe_pos.mpr (PatchHausdorffArea.normalization_pos _)
  have positiveMass : 0 ≤ normFactor * ∫ point in support, density patch.chart normal (DivergenceJets.firstJet trace point) :=
    mul_nonneg npos.le (integral_nonneg fun _ => Real.sqrt_nonneg _)
  rw [graph_area_image tube]
  change (μH[((dim + 4 : ℕ) : ℝ)] (displaced normal varied '' carrier)).toReal / normFactor = _
  rw [unionEq, measure_union disjoint movedMeas, areaMoved, ENNReal.toReal_add fixedFin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal positiveMass, add_div, agree]
  change _ + (normFactor * _) / normFactor = _
  rw [mul_div_cancel_left₀ _ npos.ne']
  rfl

theorem fullFirstArea_eq_rate (hg : ContDiff ℝ 2 height) (hs : inTube dim center height)
    (ht : ContDiff ℝ 2 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ ball (dim + 4) 2)
    (he : ContDiff ℝ 2 extension)
    (liftTest : LiftsTest (centerSet dim center) patch.chart (ball (dim + 4) 2) test extension)
    (hd : ContDiffOn ℝ 2 (density patch.chart normal) (jetStrip (ball (dim + 4) 2))) :
    fullFirstArea dim center normal height extension =
      ∫ point in tsupport test, rate (density patch.chart normal) (height ∘ patch.chart) test point := by
  have ext3 : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have regG := hg.comp_contDiffOn ((patch.regular.mono ext3).of_le (by decide : (2 : ℕ∞ω) ≤ 4))
  have line := (compact_line_derivative Metric.isOpen_ball compact inside regG ht
    (fun point hp => hs _ (chart_mem patch (ext3 (inside hp)))) hd).1
  apply HasDerivAt.deriv
  apply (line.const_add (exteriorArea patch height test normal)).congr_of_eventuallyEq
  filter_upwards [small_line tube hg.continuous he.continuous hs] with step short
  exact localized_area tube patch hg ht compact inside liftTest step short

end Cartan.SchauderLocalizedFullArea
