import Cartan.Lib.PhysicalSecantDivergence

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace
open scoped ContDiff Topology

namespace Cartan.PhysicalSecantJetEquation

open DivergenceJets PhysicalSecantHessianLimit PhysicalSecantDivergence

variable {dim : ℕ}

def chord {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (left right : Target) (weight : ℝ) := left + weight • (right - left)

def meanDerivative (flux : Jet dim → Space dim) (left right : Jet dim) : Jet dim →L[ℝ] Space dim :=
  ∫ weight in (0 : ℝ)..1, fderiv ℝ flux (chord left right weight)

theorem meanDerivative_integrable {flux : Jet dim → Space dim} {left right : Jet dim}
    (regular : ∀ weight ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 flux (chord left right weight)) :
    IntervalIntegrable (fun weight => fderiv ℝ flux (chord left right weight)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro weight member
  exact (((regular weight member).continuousAt_fderiv one_ne_zero).comp
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).continuousWithinAt

theorem meanDerivative_apply_sub {flux : Jet dim → Space dim} {left right : Jet dim}
    (regular : ∀ weight ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 flux (chord left right weight)) :
    meanDerivative flux left right (right - left) = flux right - flux left := by
  rw [meanDerivative, ContinuousLinearMap.intervalIntegral_apply (meanDerivative_integrable regular)]
  have lineDeriv (weight) : HasDerivAt (chord left right) (right - left) weight := by
    change HasDerivAt (fun weight : ℝ => left + weight • (right - left)) _ _
    simpa only [id_eq, one_smul] using (((hasDerivAt_id weight).smul_const (right - left)).const_add left)
  have along : ContinuousOn (fun weight => fderiv ℝ flux (chord left right weight) (right - left)) (Icc (0 : ℝ) 1) := by
    intro weight member
    exact ((((regular weight member).continuousAt_fderiv one_ne_zero).comp (lineDeriv weight).continuousAt).clm_apply
      continuousAt_const).continuousWithinAt
  have law := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := flux ∘ chord left right)
    (fun weight member => ((regular weight (by simpa using member)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      weight (lineDeriv weight)) (along.intervalIntegrable_of_Icc zero_le_one)
  simpa [chord, add_comm left] using law

def insertSlope (dim : ℕ) : Space dim →L[ℝ] Jet dim :=
  (0 : Space dim →L[ℝ] Space dim).prod ((0 : Space dim →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Space dim)))

def averagedFlux (flux : Jet dim → Space dim) (graph : Space dim → ℝ) (direction : Space dim)
    (step : ℝ) (point : Space dim) := meanDerivative flux (firstJet graph point) (firstJet graph (point + step • direction))

def principal (flux : Jet dim → Space dim) (graph : Space dim → ℝ) (direction : Space dim)
    (step : ℝ) (point : Space dim) := (averagedFlux flux graph direction step point).comp (insertSlope dim)

def forcing (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (graph : Space dim → ℝ) (direction : Space dim)
    (step : ℝ) (point : Space dim) := average (source ∘ firstJet graph) direction step point • direction -
      averagedFlux flux graph direction step point (direction, difference graph direction step point, 0)

theorem secant_flux {flux : Jet dim → Space dim} {graph : Space dim → ℝ} {direction point : Space dim} {step : ℝ}
    (nonzero : step ≠ 0) (here : DifferentiableAt ℝ graph point) (there : DifferentiableAt ℝ graph (point + step • direction))
    (regular : ∀ weight ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 flux
      (chord (firstJet graph point) (firstJet graph (point + step • direction)) weight)) :
    difference (flux ∘ firstJet graph) direction step point =
      averagedFlux flux graph direction step point (direction, difference graph direction step point, 0) +
      principal flux graph direction step point (gradient (difference graph direction step) point) := by
  let jets := firstJet graph
  let shifted := point + step • direction
  let linear := averagedFlux flux graph direction step point
  have secant := meanDerivative_apply_sub regular
  have jetDiff : step⁻¹ • (jets shifted - jets point) =
      (direction, difference graph direction step point, 0) + insertSlope dim (gradient (difference graph direction step) point) := by
    rw [gradient_difference here there]
    ext1
    · change step⁻¹ • (point + step • direction - point) = direction + 0
      rw [add_sub_cancel_left, inv_smul_smul₀ nonzero, add_zero]
    · ext1 <;> simp [jets, shifted, firstJet, insertSlope, difference]
  change step⁻¹ • (flux (jets shifted) - flux (jets point)) = linear _ + linear _
  rw [← secant, ← map_smul, ← map_add]
  exact congrArg linear jetDiff

theorem averaged_jet_weak {flux : Jet dim → Space dim} {source : Jet dim → ℝ} {graph : Space dim → ℝ}
    {inner outer : Set (Space dim)} {direction : Space dim} {step : ℝ}
    (innerOpen : IsOpen inner) (outerOpen : IsOpen outer) (positive : 0 < step)
    (strip : ∀ point ∈ inner, ∀ offset ∈ Icc 0 step, point + offset • direction ∈ outer)
    (graphReg : ContDiffOn ℝ 2 graph outer)
    (fluxReg : ∀ point ∈ outer, ContDiffAt ℝ 1 flux (firstJet graph point))
    (sourceReg : ∀ point ∈ outer, ContDiffAt ℝ 1 source (firstJet graph point))
    (chordReg : ∀ point ∈ inner, ∀ weight ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 flux
      (chord (firstJet graph point) (firstJet graph (point + step • direction)) weight))
    (equation : ∀ point ∈ outer, divergence flux graph point = source (firstJet graph point))
    {test : Space dim → ℝ} (testReg : ContDiff ℝ 1 test) (compact : HasCompactSupport test)
    (inside : tsupport test ⊆ inner) :
    (∫ point in inner, fderiv ℝ test point
      (principal flux graph direction step point (gradient (difference graph direction step) point) -
       forcing flux source graph direction step point)) = 0 := by
  have smooth (point) (member : point ∈ outer) := graphReg.contDiffAt (outerOpen.mem_nhds member)
  have fluxSmooth (point) (member : point ∈ outer) := (fluxReg point member).comp point (contDiffAt_firstJet (smooth point member))
  have sourceSmooth (point) (member : point ∈ outer) := (sourceReg point member).comp point (contDiffAt_firstJet (smooth point member))
  have weak := secant_weak (source := source ∘ firstJet graph) innerOpen outerOpen positive strip
    (fun point member => (fluxSmooth point member).contDiffWithinAt) (fun point member => (sourceSmooth point member).contDiffWithinAt)
    (fun point member => (divergence_eq_fieldDivergence ((fluxSmooth point member).differentiableAt one_ne_zero)).symm.trans
      (equation point member)) testReg compact inside
  apply Eq.trans _ weak
  apply setIntegral_congr_fun innerOpen.measurableSet
  intro point member
  have here : point ∈ outer := by simpa using strip point member 0 (left_mem_Icc.mpr positive.le)
  have there := strip point member step (right_mem_Icc.mpr positive.le)
  dsimp only
  rw [secant_flux positive.ne' ((smooth point here).differentiableAt (by decide))
    ((smooth _ there).differentiableAt (by decide)) (chordReg point member), forcing]
  congr 1
  abel

end Cartan.PhysicalSecantJetEquation
