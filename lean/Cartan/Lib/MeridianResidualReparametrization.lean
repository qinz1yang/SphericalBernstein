import Cartan.Lib.MeridianResidualTwoJet
import Cartan.Lib.AngularResidualTraceRules
import Cartan.Lib.RoundFrameTangentProjection

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.MeridianResidualReparametrization

open Round Angular MeridianResidualTwoJet BindingTraceCoordinateJets

set_option maxHeartbeats 1000000

def residual (dim : ℕ) (load : Vec 4 → ℝ) (chart : Vec 2 → Vec 4) (base : Vec 2) :=
  (physicalGeometry dim (slices chart) (base 0) (base 1)).trace - load (chart base)

private theorem jet_add {dim amb : ℕ} {first second : Vec dim → Vec amb} {base : Vec dim}
    (hr : ContDiffAt ℝ ∞ first base) (hs : ContDiffAt ℝ ∞ second base) :
    spatialJet (fun pos => first pos + second pos) base = spatialJet first base + spatialJet second base := by
  refine Prod.ext rfl (Prod.ext (funext fun idx => ?_) (funext fun row => funext fun col => PatchJets.second_add hr hs row col))
  exact DFunLike.congr_fun ((hr.differentiableAt (by simp)).hasFDerivAt.add (hs.differentiableAt (by simp)).hasFDerivAt).fderiv (axis idx)

theorem velocity_smooth {dim amb : ℕ} {family : Parameter dim → Vec amb} {base : Vec dim}
    (near : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ family arg) :
    ContDiffAt ℝ ∞ (slice (velocity family) 0) base := by
  have reg := contDiffAt_dAlong near.self_of_nhds (timeAxis dim)
  have read : ContinuousAt (fun site : Vec dim => ((0 : ℝ),site)) base := continuousAt_const.prodMk continuousAt_id
  apply (reg.comp (g := dAlong family (timeAxis dim)) base (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
  filter_upwards [read.tendsto.eventually near] with site hs
  exact velocity_eq_dAlong (hs.differentiableAt (by simp))

theorem transfer {dim : ℕ} {load : Vec 4 → ℝ} {base : Vec 2} {chart : Vec 2 → Vec 4}
    {actual reference : Parameter 2 → Vec 4} {drift : Vec 2 → Vec 2} {rate : ℝ}
    (smoothActual : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ actual arg)
    (smoothReference : ∀ᶠ arg in 𝓝 ((0 : ℝ), base), ContDiffAt ℝ ∞ reference arg)
    (smoothChart : ∀ᶠ site in 𝓝 base, ContDiffAt ℝ ∞ chart site)
    (smoothDrift : ∀ᶠ site in 𝓝 base, ContDiffAt ℝ ∞ drift site)
    (smoothLoad : DifferentiableAt ℝ load (chart base))
    (actualZero : slice actual 0 =ᶠ[𝓝 base] chart) (referenceZero : slice reference 0 =ᶠ[𝓝 base] chart)
    (velocities : slice (velocity actual) 0 =ᶠ[𝓝 base] fun site =>
      slice (velocity reference) 0 site + fderiv ℝ chart site (drift site))
    (equation : ∀ᶠ site in 𝓝 base, residual dim load chart site = 0)
    (cofactor : FoldedMeridianCofactor.areaNormal (chart base) (first chart base 0) (first chart base 1) ≠ 0)
    (det : (metric chart base).det ≠ 0) (gaps : ∀ idx, gap (chart base).ofLp idx ≠ 0) (axial : chart base 2 ≠ 0)
    (referenceRate : HasDerivAt (fun time => residual dim load (slice reference time) base) rate 0) :
    HasDerivAt (fun time => residual dim load (slice actual time) base) rate 0 := by
  let adjust (arg : Parameter 2) := arg.2 + arg.1 • drift arg.2
  let advect := chart ∘ adjust
  have adjustReg {arg : Parameter 2} (hr : ContDiffAt ℝ ∞ drift arg.2) : ContDiffAt ℝ ∞ adjust arg :=
    contDiffAt_snd.add (contDiffAt_fst.smul (hr.comp arg contDiffAt_snd))
  have adjustZero (site : Vec 2) : adjust (0, site) = site := by simp [adjust]
  have adjustCont : Tendsto adjust (𝓝 ((0 : ℝ),base)) (𝓝 base) := by
    simpa only [adjustZero] using (adjustReg (arg := (0,base)) smoothDrift.self_of_nhds).continuousAt.tendsto
  have regularAdvect : ∀ᶠ arg in 𝓝 ((0 : ℝ),base), ContDiffAt ℝ ∞ advect arg := by
    filter_upwards [adjustCont.eventually smoothChart, (continuous_snd.continuousAt (x := ((0:ℝ), base))).tendsto.eventually smoothDrift] with arg hc hw
    exact hc.comp (g := chart) arg (adjustReg hw)
  have advectZero : slice advect 0 = chart := funext fun site => congrArg chart (adjustZero site)
  have velocityDrift : slice (velocity advect) 0 =ᶠ[𝓝 base] fun site => fderiv ℝ chart site (drift site) := by
    filter_upwards [smoothChart] with site hs
    have jac : HasDerivAt (fun t : ℝ => adjust (t,site)) (drift site) 0 := by
      simpa [adjust] using (((hasDerivAt_id (0 : ℝ)).smul_const (drift site)).const_add site)
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 jac (adjustZero site).symm).deriv
  have advectStationary : ∀ᶠ t : ℝ in 𝓝 0, residual dim load (slice advect t) base = 0 := by
    have vary (t : ℝ) : fderiv ℝ (slice adjust t) base = ContinuousLinearMap.id ℝ (Vec 2) + t • fderiv ℝ drift base :=
      ((hasFDerivAt_id _).add ((smoothDrift.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
    have detCont : Continuous (fun t : ℝ => (ContinuousLinearMap.id ℝ (Vec 2) + t • fderiv ℝ drift base).toLinearMap.det) :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (ContinuousLinearMap.id ℝ (Vec 2) + t • fderiv ℝ drift base).toLinearMap.det :=
      continuousAt_const.eventually_lt detCont.continuousAt (by simp)
    have along : Tendsto (fun t : ℝ => adjust (t,base)) (𝓝 0) (𝓝 base) :=
      adjustCont.comp (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [pos, along.eventually smoothChart, along.eventually equation] with t ht hc he
    have changeReg : ContDiffAt ℝ 2 (slice adjust t) base :=
      (contDiffAt_id.add (smoothDrift.self_of_nhds.const_smul t)).of_le (by simp)
    have eqTrace := BindingOrientedGraphTrace.trace_of_germ dim (source := slice advect t) (chart := chart)
      (change := slice adjust t) (base := base) (EventuallyEq.rfl) changeReg (hc.of_le (by simp)) (vary t ▸ ht)
    exact (congrArg (· - load (chart (adjust (t,base)))) eqTrace).trans he
  let functional (data : SpatialJet 2 4) := traceOnJet dim data - load data.1
  let linear := fderiv ℝ functional (spatialJet chart base)
  have functionalReg : DifferentiableAt ℝ functional (spatialJet chart base) :=
    ((traceOnJet_smooth (data := spatialJet chart base) dim cofactor det gaps axial).differentiableAt (by simp)).sub
      (smoothLoad.comp (g := load) (spatialJet chart base) differentiableAt_fst)
  have computed (family : Parameter 2 → Vec 4) (reg : ∀ᶠ arg in 𝓝 ((0 : ℝ),base), ContDiffAt ℝ ∞ family arg)
      (center : slice family 0 =ᶠ[𝓝 base] chart) : HasDerivAt (fun time => residual dim load (slice family time) base)
        (linear (spatialJet (slice (velocity family) 0) base)) 0 := by
    have differential := functionalReg.hasFDerivAt.comp_hasDerivAt_of_eq (l := functional) 0
      (spatialJet_rate (family := family) reg) (spatialJet_congr center).symm
    apply differential.congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun t : ℝ => (t,base)) 0).tendsto.eventually reg] with t hs
    have sliceReg : ContDiffAt ℝ ∞ (slice family t) base := hs.comp (g := family) base (contDiffAt_const.prodMk contDiffAt_id)
    exact congrArg (· - load (slice family t base)) (trace_on_jet dim (sliceReg.of_le (by simp)))
  have zeroRate := (computed advect regularAdvect (EventuallyEq.of_eq advectZero)).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq advectStationary)
  have normalRate := (computed reference smoothReference referenceZero).unique referenceRate
  have split : slice (velocity actual) 0 =ᶠ[𝓝 base] fun site => slice (velocity reference) 0 site + slice (velocity advect) 0 site := by
    filter_upwards [velocities, velocityDrift] with site first last; rw [first, last]
  apply (computed actual smoothActual actualZero).congr_deriv
  rw [spatialJet_congr split, jet_add (velocity_smooth smoothReference) (velocity_smooth regularAdvect), map_add, zeroRate, add_zero, normalRate]

end Cartan.MeridianResidualReparametrization
