import Cartan.Lib.PhysicalAreaJetDensity

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.PhysicalGraphJetVariation

open PhysicalAreaJetDensity PhysicalChamberForms PhysicalChamberNormVariation PhysicalDistanceHomotopy
open PhysicalDistanceJetFields PhysicalMeridianRayData

variable {dim : ℕ} {center : PhysicalCenter} (data : ChamberRay dim center)

def clamp (offset : ℝ) : ℝ := max (-(1 / 1024)) (min (1 / 1024) offset)

theorem clamp_short (offset : ℝ) : |clamp offset| ≤ 1 / 1024 := by
  rw [abs_le]
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem clamp_eq {offset : ℝ} (short : |offset| ≤ 1 / 1024) : clamp offset = offset := by
  simp only [clamp, min_eq_right (abs_le.mp short).2, max_eq_right (abs_le.mp short).1]

def clipped (arg : Site × Jet dim) : Site × Jet dim := (arg.1, clamp arg.2.1, arg.2.2)

theorem continuous_clipped : Continuous (clipped (dim := dim)) := by
  unfold clipped clamp
  fun_prop

def testVector (test : JetField (dim + 6)) (site : Site) : Site × Jet dim := (0, test (data.sample site))

theorem continuous_testVector (test : JetField (dim + 6)) : Continuous (testVector data test) :=
  continuous_const.prodMk (test.continuous.comp data.sample_smooth.continuous)

def partVariation (side : Bool) (test field : JetField (dim + 6)) : ℝ :=
  ∫ site in chamber, let arg := clipped (arguments data field site)
    normSlope (weightedBlade data side arg) (fderiv ℝ (weightedBlade data side) arg (testVector data test site))

theorem continuous_partVariation (side : Bool) (test : JetField (dim + 6)) : Continuous (partVariation data side test) := by
  let arg := fun pair : JetField (dim + 6) × Site => clipped (arguments data pair.1 pair.2)
  have hc : Continuous arg := continuous_clipped.comp (continuous_arguments data)
  have smooth := weightedBlade_smooth data side
  apply continuous_integral_normSlope (value := weightedBlade data side ∘ arg)
    (speed := fun pair => fderiv ℝ (weightedBlade data side) (arg pair) (testVector data test pair.2))
  · exact smooth.continuous.comp hc
  · exact ((smooth.continuous_fderiv (by decide)).comp hc).clm_apply ((continuous_testVector data test).comp continuous_snd)
  · exact fun _ _ member => weightedBlade_ne_zero data side _ member (clamp_short _)

theorem hasDerivAt_partArea (side : Bool) (test field : JetField (dim + 6))
    (short : ∀ site, |(field (data.sample site)).1| ≤ 1 / 1024) :
    HasDerivAt (fun step : ℝ => partArea data side (field + step • test)) (partVariation data side test field) 0 := by
  let path := fun pair : ℝ × Site => (pair.2, field (data.sample pair.2) + pair.1 • test (data.sample pair.2))
  have sampleCont := data.sample_smooth.continuous.comp (continuous_snd (X := ℝ))
  have pathCont : Continuous path := continuous_snd.prodMk <|
    (field.continuous.comp sampleCont).add (continuous_fst.smul (test.continuous.comp sampleCont))
  have pathDeriv (step : ℝ) (site : Site) : HasDerivAt (fun amp => path (amp, site)) (testVector data test site) step := by
    have linear := ((hasDerivAt_id step).smul_const (test (data.sample site))).const_add (field (data.sample site))
    exact (hasDerivAt_const step site).prodMk (by simpa using linear)
  let value := weightedBlade data side ∘ path
  let speed := fun pair : ℝ × Site => fderiv ℝ (weightedBlade data side) (path pair) (testVector data test pair.2)
  have smooth := weightedBlade_smooth data side
  have speedCont : Continuous speed := ((smooth.continuous_fderiv (by decide)).comp pathCont).clm_apply
    ((continuous_testVector data test).comp continuous_snd)
  have atZero (site : Site) : path (0, site) = clipped (arguments data field site) := by
    simp only [path, clipped, arguments, zero_smul, add_zero, clamp_eq (short site)]
  have result := hasDerivAt_integral_norm (value := value) (speed := speed) (smooth.continuous.comp pathCont) speedCont
    (fun step site => (smooth.differentiable (by decide) (path (step, site))).hasFDerivAt.comp_hasDerivAt step (pathDeriv step site))
    (fun site member => by
      change weightedBlade data side (path (0, site)) ≠ 0
      rw [atZero]
      exact weightedBlade_ne_zero data side _ member (clamp_short _))
  have slope : (∫ site in chamber, normSlope (value (0, site)) (speed (0, site))) = partVariation data side test field := by
    apply setIntegral_congr_fun measurable_chamber
    intro site _
    dsimp only [value, speed, Function.comp_apply]
    rw [atZero]
  rw [← slope]
  exact result

theorem ofHeight_add_smul {height test : Height dim} (regular : ContDiff ℝ 2 height) (testReg : ContDiff ℝ 2 test)
    (step : ℝ) : ofHeight (height + step • test) (regular.add (testReg.const_smul step)) =
      ofHeight height regular + step • ofHeight test testReg := by
  apply ContinuousMap.ext
  intro point
  apply Prod.ext
  · rfl
  · exact ((regular.differentiable (by decide) point).hasFDerivAt.add
      ((testReg.differentiable (by decide) point).hasFDerivAt.const_smul step)).fderiv

end Cartan.PhysicalGraphJetVariation
