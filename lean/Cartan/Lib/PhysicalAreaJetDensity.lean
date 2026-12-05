import Cartan.Lib.PhysicalMeridianRayData
import Cartan.Lib.PhysicalChamberAreaBlade
import Cartan.Lib.PhysicalChamberNormVariation
import Cartan.Lib.PhysicalDistanceJetFields

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.PhysicalAreaJetDensity

open PhysicalMeridianRayData PhysicalChamberJets PhysicalChamberAreaBlade PhysicalChamberForms
open PhysicalChamberNormVariation PhysicalDistanceHomotopy PhysicalDistanceJetFields

abbrev Jet (dim : ℕ) := ℝ × (Vec (dim + 6) →L[ℝ] ℝ)

variable {dim : ℕ} {center : PhysicalCenter} (data : ChamberRay dim center)

def graphDifferential (arg : Site × Jet dim) : Site →L[ℝ] Vec 4 :=
  (fderiv ℝ data.ray (arg.1, arg.2.1)).comp <| (ContinuousLinearMap.id ℝ Site).prod
    (arg.2.2.comp (fderiv ℝ data.sample arg.1))

theorem graphDifferential_smooth (velocity : Site) : ContDiff ℝ 1 (fun arg => graphDifferential data arg velocity) := by
  have rayDiff : ContDiff ℝ 1 (fderiv ℝ data.ray) := data.ray_smooth.fderiv_right (by norm_num)
  have sampleDiff : ContDiff ℝ 1 (fderiv ℝ data.sample) := data.sample_smooth.fderiv_right (by norm_num)
  change ContDiff ℝ 1 (fun arg : Site × Jet dim => fderiv ℝ data.ray (arg.1, arg.2.1)
    (velocity, arg.2.2 (fderiv ℝ data.sample arg.1 velocity)))
  exact (rayDiff.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply <|
    contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).clm_apply ((sampleDiff.comp contDiff_fst).clm_apply contDiff_const))

def orbitWeight (dim : ℕ) (point : Vec 4) : ℝ := (∏ index : Fin 3, gap point.ofLp index) * point 2 ^ (dim - 1)

theorem orbitWeight_smooth (dim : ℕ) : ContDiff ℝ 1 (orbitWeight dim) := by
  unfold orbitWeight
  simp [Fin.prod_univ_three, gap]
  fun_prop

def multiplier (side : Bool) (weight : ℝ) := 1 + (weight + if side then 1 else -1) ^ 2 / 4

theorem multiplier_pos (side : Bool) (weight : ℝ) : 0 < multiplier side weight := by
  unfold multiplier
  positivity

def weightedBlade (side : Bool) (arg : Site × Jet dim) : Vec 6 :=
  multiplier side (orbitWeight dim (data.ray (arg.1, arg.2.1))) •
    minors (graphDifferential data arg (axis 0)) (graphDifferential data arg (axis 1))

theorem weightedBlade_smooth (side : Bool) : ContDiff ℝ 1 (weightedBlade data side) := by
  have weight : ContDiff ℝ 1 (fun arg : Site × Jet dim => orbitWeight dim (data.ray (arg.1, arg.2.1))) :=
    (orbitWeight_smooth dim).comp ((data.ray_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have scalar : ContDiff ℝ 1 (fun arg : Site × Jet dim => multiplier side (orbitWeight dim (data.ray (arg.1, arg.2.1)))) := by
    unfold multiplier
    fun_prop
  exact scalar.smul (minors_smooth.comp ((graphDifferential_smooth data (axis 0)).prodMk (graphDifferential_smooth data (axis 1))))

theorem weightedBlade_ne_zero (side : Bool) (arg : Site × Jet dim) (member : arg.1 ∈ chamber)
    (short : |arg.2.1| ≤ 1 / 1024) : weightedBlade data side arg ≠ 0 := by
  apply smul_ne_zero (multiplier_pos ..).ne'
  apply minors_ne_zero _
  apply Function.Injective.comp (data.ray_rank arg.1 member arg.2.1 short)
  exact fun _ _ he => congrArg Prod.fst he

def arguments (field : JetField (dim + 6)) (site : Site) : Site × Jet dim := (site, field (data.sample site))

theorem continuous_arguments : Continuous (fun pair : JetField (dim + 6) × Site => arguments data pair.1 pair.2) := by
  unfold arguments
  exact continuous_snd.prodMk (continuous_eval.comp (continuous_fst.prodMk (data.sample_smooth.continuous.comp continuous_snd)))

theorem density_eq {height : Height dim} (regular : ContDiff ℝ 2 height) {site : Site} (member : site ∈ chamber) :
    (physicalGeometry dim (displacedSection dim center height) site.1 site.2).density =
      ‖weightedBlade data true (arguments data (ofHeight height regular) site)‖ -
      ‖weightedBlade data false (arguments data (ofHeight height regular) site)‖ := by
  let arg := arguments data (ofHeight height regular) site
  let toRay := fun next : Site => (next, height (data.sample next))
  have sampled := (regular.differentiable (by decide)).differentiableAt (x := data.sample site) |>.hasFDerivAt.comp site
    ((data.sample_smooth.differentiable (by decide)).differentiableAt.hasFDerivAt)
  have lifted := (hasFDerivAt_id site).prodMk sampled
  have diff : HasFDerivAt (data.ray ∘ toRay) (graphDifferential data arg) site :=
    ((data.ray_smooth.differentiable (by decide)).differentiableAt.hasFDerivAt).comp site lifted
  have agrees : Function.uncurry (displacedSection dim center height) =ᶠ[𝓝 site] data.ray ∘ toRay := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with next hnext
    change Round.normalPoint _ _ (height _) = data.ray (next, height (data.sample next))
    rw [data.ray_eq next hnext, data.sample_eq next hnext]
  have actual := diff.congr_of_eventuallyEq agrees
  let frame := fun index => derivAxis index (displacedSection dim center height) site.1 site.2
  have tangent (index : Fin 2) : frame index = graphDifferential data arg (axis index) := by
    rw [show frame index = _ from axis_eq_fderiv actual.differentiableAt index, actual.fderiv]
  change √(Matrix.gram ℝ frame).det * _ * _ = ‖weightedBlade data true arg‖ - ‖weightedBlade data false arg‖
  rw [mul_assoc, gram_sqrt, tangent, tangent]
  change _ * orbitWeight dim (displacedSection dim center height site.1 site.2) = _
  have point : displacedSection dim center height site.1 site.2 = data.ray (arg.1, arg.2.1) := agrees.eq_of_nhds
  rw [point]
  simp only [weightedBlade, norm_smul, Real.norm_eq_abs, abs_of_pos (multiplier_pos _ _)]
  simp only [multiplier, ite_true, Bool.false_eq_true, ite_false]
  ring

def partArea (side : Bool) (field : JetField (dim + 6)) :=
  ∫ site in chamber, ‖weightedBlade data side (arguments data field site)‖

theorem graphArea_eq {height : Height dim} (regular : ContDiff ℝ 2 height) :
    graphArea dim center height = calibration dim * (partArea data true (ofHeight height regular) -
      partArea data false (ofHeight height regular)) := by
  let field := ofHeight height regular
  have cont (side : Bool) : Continuous (fun site => ‖weightedBlade data side (arguments data field site)‖) :=
    ((weightedBlade_smooth data side).continuous.comp ((continuous_arguments data).comp (continuous_const.prodMk continuous_id))).norm
  have finite (side : Bool) : IntegrableOn (fun site => ‖weightedBlade data side (arguments data field site)‖) chamber :=
    ((cont side).continuousOn.integrableOn_compact compact_rectangle).mono_set chamber_subset_rectangle
  rw [graphArea, chamberIntegral_of_extension ((cont true).sub (cont false)) (fun _ member => density_eq data regular member)]
  exact congrArg (calibration dim * ·) (integral_sub (finite true) (finite false))

end Cartan.PhysicalAreaJetDensity
