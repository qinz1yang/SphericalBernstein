import Cartan.Lib.PhysicalHessianProbeAction
import Cartan.Lib.ShortGraphFullAreaLinearForm
import Cartan.Proof.schauder_patch_compact_test_lift

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalHessianCalibratedProbe

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
open PhysicalHessianEnergyCore PhysicalHessianBallDensities PhysicalHessianFiberBlocks
open PhysicalSchauderLinearJets PhysicalHessianCompactProbeRate PhysicalPolarTestAverage DivergenceJets

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem localizes_of_calibration (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} {shift factor massFactor : ℝ} {form : PhysicalHessianEnergyCore.Form (Test dim center)} (atlas : CenterAtlas dim center)
    (signed : SignedC2 dim center height) (gate : Gate dim center height (49 / 100000))
    (holder : HasHolderTrace dim center 2 height) (shifted : ShiftedForm height shift form) (factorPos : 0 < factor)
    (areaLaw : ∀ graph : Height dim, SignedC2 dim center graph → inTube dim center graph →
      ∀ test : Test dim center, firstArea dim center graph test.val = factor * fullFirstArea dim center normal graph test.val)
    (massLaw : ∀ index probe, BallProbe probe → ∀ extension : Height dim, ContDiff ℝ 2 extension →
      LiftsTest (centerSet dim center) (atlas.patch index).chart (ball (dim + 4) 2) probe extension →
      ∀ field : Height dim, ContinuousOn field (centerSet dim center) → SignedTrace dim center field →
        massPair dim center field (projected extension) = ballLoad (fun point =>
          (massFactor * volumeDensity (density (atlas.patch index).chart normal) point) * field ((atlas.patch index).chart point)) probe) :
    Localizes atlas form := by
  intro index
  let patch := atlas.patch index
  let integrand := density patch.chart normal
  let graph := height ∘ patch.chart
  have short : inTube dim center height := fun point member => by linarith [gate.1 point member]
  obtain ⟨coeff, prinEq, potEq, weightEq⟩ := exists_ball_coefficients tube patch gate holder shift factor massFactor factorPos
  refine ⟨coeff, ?_⟩
  intro probe probeData
  have probeReg := probeData.1.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  obtain ⟨ext, extReg, liftProbe⟩ := Proof.schauder_patch_compact_test_lift _ _ _ patch probe probeReg probeData.2.1 probeData.2.2
  let test : Test dim center := ⟨projected ext, projected_signed center extReg⟩
  have load (field : Height dim) (continuousField : ContinuousOn field (centerSet dim center))
      (signedField : SignedTrace dim center field) : massPair dim center field test.val =
        ballLoad (fun point => coeff.weight point * field (patch.chart point)) probe := by
    rw [weightEq]
    exact massLaw index probe probeData ext extReg liftProbe field continuousField signedField
  refine ⟨test, ?_, fun field signedField trace => ?_⟩
  · intro direction
    let localDirection := direction.val ∘ patch.chart
    have variation := shifted.variation direction test
    have full := fullFirstArea_derivative tube patch signed.regular direction.property.regular short probeReg
      probeData.2.1 probeData.2.2 extReg liftProbe
    have equal : (fun step : ℝ => firstArea dim center (height + step • direction.val) test.val) =ᶠ[𝓝 0]
        fun step : ℝ => factor * fullFirstArea dim center normal (height + step • direction.val) ext := by
      filter_upwards [SchauderShortGraphMass.small_line tube signed.regular.continuous direction.property.regular.continuous short]
        with step stepShort
      let moved : Test dim center := (⟨height, signed⟩ : Test dim center) + step • direction
      have signedAt : SignedC2 dim center (height + step • direction.val) := moved.property
      obtain ⟨functional, represents⟩ := ShortGraphFullAreaLinearForm.fullFirstArea_representation tube signedAt.regular stepShort
      exact (areaLaw _ signedAt stepShort test).trans (congrArg (factor * ·)
        (PhysicalPolarJetPairing.projection_preserves tube signedAt functional represents extReg).symm)
    have hess := variation.unique ((full.const_mul factor).congr_of_eventuallyEq equal)
    have inside : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
    have chartReg := (patch.regular.mono inside).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
    have jetReg : ContDiffOn ℝ 1 (firstJet graph) (ball (dim + 4) 2) := fun point member =>
      (contDiffAt_firstJet (order := 1) (signed.regular.comp_contDiffOn chartReg |>.contDiffAt
        (Metric.isOpen_ball.mem_nhds member))).contDiffWithinAt
    have maps : MapsTo (firstJet graph) (ball (dim + 4) 2) (openJets (dim + 4)) := fun point member =>
      ⟨inside member, abs_lt.mp (short _ (SchauderPatchRayCoordinates.chart_mem patch (inside member))), mem_univ _⟩
    obtain ⟨pp, mixed, vertical, den⟩ := patch_fiber_blocks tube patch
    have action := PhysicalHessianProbeAction.action_eq_second_rate (graph := graph) (direction := localDirection)
      prinEq potEq weightEq den maps ((pp.continuousOn.comp jetReg.continuousOn maps))
      ((mixed.of_le (by decide)).comp jetReg maps) (vertical.continuousOn.comp jetReg.continuousOn maps)
      ((direction.property.regular.comp_contDiffOn chartReg).of_le (by decide)) probeData
    have massEq := load direction.val direction.property.regular.continuous.continuousOn
      ⟨direction.property.rotated, direction.property.reflected⟩
    change massPair dim center direction.val test.val = ballLoad (fun point => coeff.weight point * localDirection point) probe at massEq
    change form direction test = coeff.action localDirection probe
    rw [action, ← massEq]
    exact (sub_eq_iff_eq_add.mp hess)
  · obtain ⟨rep, _, agrees, reg⟩ := trace
    exact load field ((reg.regular.continuousOn.mono (subset_univ _)).congr (fun _ member => (agrees member).symm)) signedField

end Cartan.PhysicalHessianCalibratedProbe
