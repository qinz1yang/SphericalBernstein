import Cartan.Lib.SchauderLocalizedFullArea
import Cartan.Proof.schauder_tube_density_regular

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace Cartan.PhysicalHessianCompactProbeRate

open DivergenceJets SchauderSupportedJetDerivative PhysicalDistanceHomotopy PhysicalDistanceSchauder
open PhysicalSchauderAtlas PhysicalSchauderVariation

variable {dim : ℕ}

def secondRate (density : Jet dim → ℝ) (graph direction probe : Vec dim → ℝ) (point : Vec dim) :=
  fderiv ℝ (fderiv ℝ density) (firstJet graph point) (increment direction point) (increment probe point)

theorem compact_rate_derivative {domain support : Set (Vec dim)}
    (openDomain : IsOpen domain) (compact : IsCompact support) (inside : support ⊆ domain)
    {graph direction probe : Vec dim → ℝ} (graphReg : ContDiffOn ℝ 2 graph domain)
    (directionReg : ContDiffOn ℝ 2 direction domain) (probeReg : ContDiff ℝ 2 probe)
    (short : ∀ point ∈ support, |graph point| < 1 / 1024) {density : Jet dim → ℝ}
    (densityReg : ContDiffOn ℝ 2 density (jetStrip domain)) :
    HasDerivAt (fun step : ℝ => ∫ point in support, rate density (graph + step • direction) probe point)
      (∫ point in support, secondRate density graph direction probe point) 0 := by
  have stripOpen : IsOpen (jetStrip domain) :=
    (openDomain.preimage continuous_fst).inter (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have incCont {field : Vec dim → ℝ} (reg : ContDiffOn ℝ 2 field domain) {point : Vec dim} (member : point ∈ domain) :
      ContinuousAt (increment field) point := by
    have jet := (contDiffAt_firstJet (order := 1) (reg.contDiffAt (openDomain.mem_nhds member))).continuousAt
    exact continuousAt_const.prodMk jet.snd
  have pathCont {pair : ℝ × Vec dim} (member : pair.2 ∈ domain) : ContinuousAt (pathJet graph direction) pair :=
    ((contDiffAt_firstJet (order := 1) (graphReg.contDiffAt (openDomain.mem_nhds member))).continuousAt.comp
      continuous_snd.continuousAt).add (continuous_fst.continuousAt.smul ((incCont directionReg member).comp continuous_snd.continuousAt))
  have near : ∀ᶠ step : ℝ in 𝓝 0, ∀ point ∈ support, pathJet graph direction (step, point) ∈ jetStrip domain := by
    apply compact.eventually_forall_of_forall_eventually
    intro point member
    apply (pathCont (pair := (0, point)) (inside member)).preimage_mem_nhds (stripOpen.mem_nhds ?_)
    simpa [pathJet, firstJet, jetStrip] using And.intro (inside member) (short point member)
  obtain ⟨times, ⟨around, timesCompact⟩, valid⟩ := (compact_basis_nhds (0 : ℝ)).mem_iff.mp near
  have regular {pair : ℝ × Vec dim} (member : pair ∈ times ×ˢ support) :=
    densityReg.contDiffAt (stripOpen.mem_nhds (valid member.1 _ member.2))
  let value := fun pair : ℝ × Vec dim => fderiv ℝ density (pathJet graph direction pair) (increment probe pair.2)
  let speed := fun pair : ℝ × Vec dim => fderiv ℝ (fderiv ℝ density) (pathJet graph direction pair)
    (increment direction pair.2) (increment probe pair.2)
  have valueCont : ContinuousOn value (times ×ˢ support) := fun pair member =>
    ((((regular member).continuousAt_fderiv (by decide)).comp (pathCont (inside member.2))).clm_apply
      ((incCont probeReg.contDiffOn (inside member.2)).comp continuous_snd.continuousAt)).continuousWithinAt
  have speedCont : ContinuousOn speed (times ×ˢ support) := fun pair member =>
    ((((((regular member).fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)).comp
      (pathCont (inside member.2))).clm_apply ((incCont directionReg (inside member.2)).comp continuous_snd.continuousAt)).clm_apply
      ((incCont probeReg.contDiffOn (inside member.2)).comp continuous_snd.continuousAt)).continuousWithinAt
  have has := Variation.hasDerivAt_setIntegral_compact (measure := volume) timesCompact compact around valueCont speedCont
    (fun step timeMem point member => by
      have line : HasDerivAt (fun amp => pathJet graph direction (amp, point)) (increment direction point) step := by
        simpa [pathJet] using ((hasDerivAt_id step).smul_const (increment direction point)).const_add (firstJet graph point)
      have chain := (((regular (pair := (step,point)) ⟨timeMem, member⟩).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt step line
      exact (ContinuousLinearMap.apply ℝ ℝ (increment probe point)).hasFDerivAt.comp_hasDerivAt step chain)
  apply (has.congr_deriv (by simp [speed, pathJet, secondRate])).congr_of_eventuallyEq
  filter_upwards with step
  apply setIntegral_congr_fun compact.measurableSet
  intro point member
  exact congrArg (fun jet => fderiv ℝ density jet (increment probe point))
    (firstJet_add_line ((graphReg.contDiffAt (openDomain.mem_nhds (inside member))).differentiableAt (by decide))
      ((directionReg.contDiffAt (openDomain.mem_nhds (inside member))).differentiableAt (by decide)) step)

theorem fullFirstArea_derivative {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) {height direction extension : Height dim}
    (heightReg : ContDiff ℝ 2 height) (directionReg : ContDiff ℝ 2 direction) (short : inTube dim center height)
    {probe : Vec (dim + 4) → ℝ} (probeReg : ContDiff ℝ 2 probe) (compact : HasCompactSupport probe)
    (inside : tsupport probe ⊆ ball (dim + 4) 2) (extReg : ContDiff ℝ 2 extension)
    (liftProbe : LiftsTest (centerSet dim center) patch.chart (ball (dim + 4) 2) probe extension) :
    HasDerivAt (fun step : ℝ => fullFirstArea dim center normal (height + step • direction) extension)
      (∫ point in tsupport probe, secondRate (density patch.chart normal) (height ∘ patch.chart)
        (direction ∘ patch.chart) probe point) 0 := by
  have incl : ball (dim + 4) 2 ⊆ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num)
  have chartReg := (patch.regular.mono incl).of_le (by decide : (2 : ℕ∞ω) ≤ 4)
  have chartShort : ∀ point ∈ tsupport probe, |(height ∘ patch.chart) point| < 1 / 1024 :=
    fun point member => short _ (SchauderShortGraphPatchGeometry.chart_mem patch (incl (inside member)))
  have reg := Proof.schauder_tube_density_regular dim center normal tube patch
  apply (compact_rate_derivative Metric.isOpen_ball compact inside (heightReg.comp_contDiffOn chartReg)
    (directionReg.comp_contDiffOn chartReg) probeReg chartShort reg).congr_of_eventuallyEq
  filter_upwards [SchauderShortGraphMass.small_line tube heightReg.continuous directionReg.continuous short] with step stepShort
  exact SchauderLocalizedFullArea.fullFirstArea_eq_rate tube patch (heightReg.add (contDiff_const.smul directionReg)) stepShort
    probeReg compact inside extReg liftProbe reg

end Cartan.PhysicalHessianCompactProbeRate
