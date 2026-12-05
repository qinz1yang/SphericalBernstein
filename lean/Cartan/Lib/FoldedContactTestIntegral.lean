import Cartan.Lib.FoldedContactNormalizedHessian
import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.CylinderTestJets

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Cartan.FoldedContactTestIntegral

open Folded SharpContinuation FoldedChamberHessianFiber FoldedContactGram

abbrev strip := CylinderChamberDensity.strip

def chamber (field : ℝ × ℝ → ℝ) := ∫ time : ℝ, ∫ label in (0 : ℝ)..(Real.pi / 6), field (time,label)

theorem chamber_eq {field : ℝ × ℝ → ℝ} (hf : Integrable field CylinderTestJets.stripMeasure) :
    chamber field = ∫ arg, field arg ∂CylinderTestJets.stripMeasure := by
  unfold chamber
  rw [CylinderTestJets.stripMeasure, integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [] with time
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo]

theorem integrable_of_test (test : chamberTests) {field : ℝ × ℝ → ℝ}
    (cont : ContinuousOn field strip) (vanish : ∀ arg ∉ tsupport test.val, field arg = 0) :
    Integrable field CylinderTestJets.stripMeasure := by
  have support : tsupport field ⊆ tsupport test.val :=
    closure_minimal (fun arg ha => by_contra fun hn => ha (vanish arg hn)) (isClosed_tsupport _)
  have facts := CylinderChamberDensity.test_properties test
  have compact : HasCompactSupport field := facts.2.1.of_isClosed_subset (isClosed_tsupport field) support
  have global : Continuous field := by
    apply continuous_iff_continuousAt.mpr
    intro site
    by_cases hs : site ∈ strip
    · exact (cont site hs).continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hs)
    · have out : site ∉ tsupport test.val := fun h => hs (facts.2.2 h)
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport test.val).isOpen_compl.mem_nhds out] with arg h using vanish arg h
  rw [CylinderTestJets.stripMeasure_eq]
  exact (global.integrable_of_hasCompactSupport compact).integrableOn

structure ContinuousSlice (points : Field (Vec 3)) (param : ℝ) (site : ℝ × ℝ) : Prop where
  length : ContinuousAt (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).length) site
  jac : ContinuousAt (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).jac) site
  speed : ContinuousAt (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).speed) site
  drift : ContinuousAt (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).drift) site
  curv : ∀ index : Fin 4, ContinuousAt (fun arg : ℝ × ℝ => (measureSlice points param arg.1 arg.2).curv index) site
  speedZ : ContinuousAt (Function.uncurry (speedRate points param)) site

theorem continuous_slice {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    {site : ℝ × ℝ} (inside : site ∈ strip) : ContinuousSlice points param site := by
  let sl := fun arg : ℝ × ℝ => measureSlice points param arg.1 arg.2
  let point := Function.uncurry points
  let ang := Function.uncurry (derivAxis 1 points)
  let normal := Function.uncurry (sliceNormal points)
  let vel := fun arg : ℝ × ℝ => timeRate param arg.1 • derivAxis 0 points arg.1 arg.2
  have near := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have smooth := (regular.1 site inside).contDiffAt near
  obtain ⟨unit, pos, gaps⟩ := regular.2 site.1 site.2 inside.2
  have unitNear : ∀ᶠ arg in 𝓝 site, ‖points arg.1 arg.2‖ = 1 :=
    eventually_of_mem near fun arg ha => (regular.2 arg.1 arg.2 ha.2).1
  have smooth₁ : ContDiffAt ℝ 1 point site := smooth.of_le (by decide)
  have ang₁ : ContDiffAt ℝ 1 ang site := CylinderInteriorPartialJets.axis_regular 1 smooth
  have cross₁ := SquarePerturbedInverseChart.cross_regular smooth₁ ang₁
  have orth := FoldedContactFrameCalculus.unit_partial (smooth.differentiableAt (by decide)) unitNear 1
  have crossNe : crossVec (point site) (ang site) ≠ 0 :=
    norm_ne_zero_iff.mp ((FoldedContactFrameCalculus.cross_norm unit orth).trans_ne pos.ne')
  have normal₁ : ContDiffAt ℝ 1 normal site := SquareRoundSpatialModel.direction_regular cross₁ crossNe
  have rate₁ : ContDiffAt ℝ 1 (fun arg : ℝ × ℝ => timeRate param arg.1) site := by
    unfold timeRate; fun_prop (disch := first | positivity | have := Real.exp_pos (2 * site.1); positivity)
  have vel₁ : ContDiffAt ℝ 1 vel site := rate₁.smul (CylinderInteriorPartialJets.axis_regular 0 smooth)
  have speed₁ : ContDiffAt ℝ 1 (fun arg => (sl arg).speed) site := vel₁.inner ℝ normal₁
  have len := (ang₁.norm ℝ (norm_pos_iff.mp pos)).continuousAt
  have drift := (vel₁.inner ℝ ang₁).continuousAt.div (len.pow 2) (pow_ne_zero 2 pos.ne')
  have cosPos : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [inside.2.1, Real.pi_pos], by linarith [inside.2.2]⟩
  have gap (index : Fin 3) : ContinuousAt (fun arg => sliceGap (point arg) index) site :=
    (FoldedOrbitGapForms.gap_continuous index).continuousAt.comp smooth₁.continuousAt
  have product : ContinuousAt (fun arg => ∏ index : Fin 3, sliceGap (point arg) index) site := by
    simp only [Fin.prod_univ_three]
    exact ((gap 0).mul (gap 1)).mul (gap 2)
  have jac : ContinuousAt (fun arg => (sl arg).jac) site := (len.mul product).div (by fun_prop) cosPos.ne'
  refine ⟨len, jac, speed₁.continuousAt, drift, ?_, (CylinderInteriorPartialJets.axis_regular
    (field := fun time label => (measureSlice points param time label).speed) (order := 0) 1 speed₁).continuousAt⟩
  refine Fin.cases ?_ (fun index => ?_)
  · have acc := (CylinderInteriorPartialJets.axis_regular (field := derivAxis 1 points) (order := 0) 1 ang₁).continuousAt
    exact (acc.inner normal₁.continuousAt).div (len.pow 2) (pow_ne_zero 2 pos.ne')
  · exact (((FoldedOrbitGapForms.gap_continuous index).continuousAt.comp normal₁.continuousAt).neg).div
      (gap index) (gaps index).ne'

def shiftedJet (points : Field (Vec 3)) (param shift : ℝ) (test : chamberTests) (arg : ℝ × ℝ) :=
  let radial := CylinderChamberDensity.radialD test.val arg
  let angular := CylinderChamberDensity.angularD test.val arg
  MovingWindowForms.radialMass param arg.1 * (3 * Real.cos (3 * arg.2)) *
    CylinderBranchJetBounds.jetDensity (measureSlice points param arg.1 arg.2) (speedRate points param arg.1 arg.2)
      shift ![timeRate param arg.1 * radial, angular] (test.val arg)

theorem shifted_integrable {points : Field (Vec 3)} {param : ℝ} (hp : 0 ≤ param) (regular : Regular points)
    (shift : ℝ) (test : chamberTests) : Integrable (shiftedJet points param shift test) CylinderTestJets.stripMeasure := by
  apply integrable_of_test test
  · intro site hs
    apply ContinuousAt.continuousWithinAt
    let sl := fun arg : ℝ × ℝ => measureSlice points param arg.1 arg.2
    have jets := continuous_slice hp regular hs
    have len := jets.length
    have jac := jets.jac
    have speed := jets.speed
    have drift := jets.drift
    have speedZ := jets.speedZ
    have curv := jets.curv
    have sum : ContinuousAt (fun arg => ∑ index, (sl arg).curv index) site := by fun_prop
    have squares : ContinuousAt (fun arg => ∑ index, (sl arg).curv index ^ 2) site := by fun_prop
    have lengthPos := (regular.2 site.1 site.2 hs.2).2.1
    change 0 < (sl site).length at lengthPos
    have denom : 0 < 1 + (sl site).speed ^ 2 := by positivity
    have timeC := (CylinderTailWeight.rate_continuous param).continuousAt.comp (continuousAt_fst (p := site))
    have massC := (CylinderTailWeight.mass_continuous hp).continuousAt.comp (continuousAt_fst (p := site))
    have radial := (CylinderChamberDensity.radial_continuous test).continuousAt (x := site)
    have angular := (CylinderChamberDensity.angular_continuous test).continuousAt (x := site)
    have ht := (CylinderChamberDensity.test_properties test).1.continuous.continuousAt (x := site)
    unfold shiftedJet CylinderBranchJetBounds.jetDensity
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    change ContinuousAt (fun arg => MovingWindowForms.radialMass param arg.1 * (3 * Real.cos (3 * arg.2)) *
      ((sl arg).jac * √(1 + (sl arg).speed ^ 2) * _)) site
    fun_prop (disch := first | assumption | positivity | exact denom.ne' | exact lengthPos.ne')
  · intro arg h
    simp [shiftedJet, CylinderChamberDensity.radialD, CylinderChamberDensity.angularD,
      fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h, CylinderBranchJetBounds.jetDensity]

end Cartan.FoldedContactTestIntegral
