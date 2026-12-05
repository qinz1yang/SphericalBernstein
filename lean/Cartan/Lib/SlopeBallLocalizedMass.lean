import Cartan.Lib.SlopeBallGraphMass
import Cartan.Lib.PhysicalSlopeAreaTesting
import Cartan.Lib.SchauderShortGraphMass
import Cartan.Lib.SchauderSupportedJetDerivative

noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace Cartan.SlopeBallLocalizedMass

open PhysicalDistanceHomotopy PhysicalSignedTube PhysicalSlopeCharts PhysicalSlopeAreaTesting
open SchauderShortGraphMass SchauderSupportedJetDerivative

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : SignedTube dim center normal)
  (chart : BallChart (dim + 4) (dim + 6) (Carrier dim center))
  {height lift : Height dim} {test : Vec (dim + 4) → ℝ}

theorem param_mem {point : Vec (dim + 4)} (member : point ∈ ball 0 4) : chart.param point ∈ Carrier dim center := by
  have belongs := mem_image_of_mem chart.param member
  rw [chart.image_eq] at belongs
  exact belongs.1

def exteriorMass (normal : Vec (dim + 6) → Vec (dim + 6)) (height : Height dim)
    (test : Vec (dim + 4) → ℝ) : ℝ :=
  (μH[((dim + 4 : ℕ) : ℝ)] (displaced normal height '' (Carrier dim center \ chart.param '' tsupport test))).toReal

include tube

theorem area_line (rayReg : RegularRay chart.param (normal ∘ chart.param))
    (heightReg : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ ball 0 4) (liftOn : EqOn (lift ∘ chart.param) test (ball 0 4))
    (liftOff : EqOn lift 0 (Carrier dim center \ chart.region)) (step : ℝ)
    (short : PhysicalSchauderVariation.inTube dim center (height + step • lift)) :
    (area (Round.graph (surface dim center) normal (height + step • lift))).toReal =
      exteriorMass chart normal height test + (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
        ∫ point in tsupport test, density chart.param (normal ∘ chart.param)
          (pathJet (height ∘ chart.param) test (step, point)) := by
  let support := tsupport test
  let carrier := Carrier dim center
  let piece := chart.param '' support
  let exterior := carrier \ piece
  let fixed := displaced normal height '' exterior
  let varied := height + step • lift
  let graph := height ∘ chart.param
  let trace := graph + step • test
  let moved := Round.graphChart chart.param (normal ∘ chart.param) trace
  have sub : piece ⊆ carrier := by
    rintro _ ⟨point, member, rfl⟩
    exact param_mem chart (inside member)
  have pointEq {point} (member : point ∈ support) : varied (chart.param point) = trace point := by
    change height (chart.param point) + step • lift (chart.param point) = _
    rw [show lift (chart.param point) = test point from liftOn (inside member)]
    rfl
  have onPiece {point} (member : point ∈ support) : displaced normal varied (chart.param point) = moved point := by
    change Round.normalPoint _ _ (varied (chart.param point)) = _
    rw [pointEq member]
    rfl
  have fixedEq : displaced normal varied '' exterior = fixed := by
    apply image_congr
    intro point member
    have liftZero : lift point = 0 := by
      by_cases localPoint : point ∈ chart.region
      · have inImage : point ∈ chart.param '' ball 0 4 := chart.image_eq.symm ▸ ⟨member.1, localPoint⟩
        obtain ⟨base, baseMem, rfl⟩ := inImage
        have offSupport : base ∉ support := fun hs => member.2 ⟨base, hs, rfl⟩
        exact (liftOn baseMem).trans (image_eq_zero_of_notMem_tsupport offSupport)
      · exact liftOff ⟨member.1, localPoint⟩
    simp [displaced, varied, liftZero]
  have movedEq : displaced normal varied '' piece = moved '' support := by
    rw [show piece = chart.param '' support from rfl, image_image]
    exact image_congr fun _ member => onPiece member
  have unionEq : displaced normal varied '' carrier = fixed ∪ moved '' support := by
    rw [← fixedEq, ← movedEq, ← image_union, sdiff_union_of_subset sub]
  have globalInj := displaced_inj tube short
  have disjoint : Disjoint fixed (moved '' support) := by
    rw [← fixedEq, ← movedEq]
    exact (disjoint_sdiff_left : Disjoint exterior piece).image globalInj sdiff_subset sub
  have paramAt {point} (member : point ∈ support) : ContDiffAt ℝ 2 chart.param point :=
    (chart.paramRegular.contDiffAt (isOpen_ball.mem_nhds (inside member))).of_le (by decide)
  have normalAt {point} (member : point ∈ support) : ContDiffAt ℝ 2 (normal ∘ chart.param) point :=
    (rayReg.1.contDiffAt (isOpen_ball.mem_nhds (inside member))).of_le (by decide)
  have traceAt {point} (member : point ∈ support) : ContDiffAt ℝ 2 trace point :=
    (heightReg.contDiffAt.comp _ (paramAt member)).add (contDiffAt_const.smul testReg.contDiffAt)
  have movedAt {point} (member : point ∈ support) : ContDiffAt ℝ 2 moved point :=
    ((traceAt member).cos.smul (paramAt member)).add ((traceAt member).sin.smul (normalAt member))
  have movedMeas : MeasurableSet (moved '' support) :=
    (compact.image_of_continuousOn (fun _ member => (movedAt member).continuousAt.continuousWithinAt)).measurableSet
  have movedInj : InjOn moved support := by
    intro left leftMem right rightMem same
    exact chart.leftInverse.injOn (inside leftMem) (inside rightMem)
      (globalInj (param_mem chart (inside leftMem)) (param_mem chart (inside rightMem))
        ((onPiece leftMem).trans (same.trans (onPiece rightMem).symm)))
  have movedRank (point) (member : point ∈ support) : Function.Injective (fderiv ℝ moved point) :=
    SlopeBallGraphMass.graph_rank chart.paramRegular rayReg (inside member) ((traceAt member).differentiableAt (by decide))
      (pointEq member ▸ short _ (param_mem chart (inside member)))
  have areaMoved := SchauderCompactGraphArea.compact_graph_mass (chart := chart.param) (normal := normal)
    (graph := trace) compact (fun _ member => (paramAt member).of_le (by decide))
    (fun _ member => (normalAt member).of_le (by decide)) (fun _ member => (traceAt member).of_le (by decide))
    movedRank movedInj
  have agree : (∫ point in support, PhysicalSchauderAtlas.density chart.param normal (DivergenceJets.firstJet trace point)) =
      ∫ point in support, density chart.param (normal ∘ chart.param) (pathJet graph test (step, point)) := by
    apply setIntegral_congr_fun compact.measurableSet
    intro point member
    have jetEq : DivergenceJets.firstJet trace point = pathJet graph test (step, point) :=
      firstJet_add_line ((heightReg.contDiffAt.comp _ (paramAt member)).differentiableAt (by decide))
        (testReg.differentiable (by decide) point) step
    exact (SlopeBallGraphMass.density_eq_atlas ((paramAt member).differentiableAt (by decide))
      ((normalAt member).differentiableAt (by decide)) (trace point) (gradient trace point)).symm.trans
        (congrArg (density chart.param (normal ∘ chart.param)) jetEq)
  have fixedFinite : μH[((dim + 4 : ℕ) : ℝ)] fixed ≠ ⊤ :=
    ((measure_mono (image_mono (sdiff_subset : exterior ⊆ carrier))).trans_lt (mass_finite tube heightReg)).ne
  have nonneg : 0 ≤ (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
      ∫ point in support, density chart.param (normal ∘ chart.param) (pathJet graph test (step, point)) :=
    mul_nonneg (PatchHausdorffArea.normalization _).coe_nonneg (integral_nonneg fun _ => Real.sqrt_nonneg _)
  rw [graph_area_image tube]
  change (μH[((dim + 4 : ℕ) : ℝ)] (displaced normal varied '' carrier)).toReal = _
  rw [unionEq, measure_union disjoint movedMeas, areaMoved, agree, ENNReal.toReal_add fixedFinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal nonneg]
  rfl

theorem areaRate_eq (rayReg : RegularRay chart.param (normal ∘ chart.param))
    (densityReg : ContDiffOn ℝ 2 (density chart.param (normal ∘ chart.param)) (jetStrip (dim + 4)))
    (heightReg : ContDiff ℝ 2 height) (short : PhysicalSchauderVariation.inTube dim center height)
    (testReg : ContDiff ℝ 2 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ ball 0 4)
    (liftReg : ContDiff ℝ 2 lift) (liftOn : EqOn (lift ∘ chart.param) test (ball 0 4))
    (liftOff : EqOn lift 0 (Carrier dim center \ chart.region)) :
    areaRate dim center normal height lift = (PatchHausdorffArea.normalization (dim + 4) : ℝ) *
      ∫ point in tsupport test, rate (density chart.param (normal ∘ chart.param)) (height ∘ chart.param) test point := by
  have graphReg := heightReg.comp_contDiffOn (chart.paramRegular.of_le (show (2 : ℕ∞ω) ≤ 4 by decide))
  have line := (compact_line_derivative isOpen_ball compact inside graphReg testReg
    (fun point member => short _ (param_mem chart (inside member))) densityReg).1
  apply HasDerivAt.deriv
  apply ((line.const_mul (PatchHausdorffArea.normalization (dim + 4) : ℝ)).const_add
    (exteriorMass chart normal height test)).congr_of_eventuallyEq
  filter_upwards [small_line tube heightReg.continuous liftReg.continuous short] with step valid
  exact area_line tube chart rayReg heightReg testReg compact inside liftOn liftOff step valid

end Cartan.SlopeBallLocalizedMass
