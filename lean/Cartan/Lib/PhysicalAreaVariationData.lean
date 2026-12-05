import Cartan.Lib.PhysicalAreaSpatialRegularity
import Cartan.Lib.PhysicalAreaFiberVariation

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.PhysicalAreaVariationData

open PhysicalAreaChamberJets PhysicalAreaChamberMeasure PhysicalDistanceMassForms PhysicalDistanceHomotopy
open PhysicalChamberForms PhysicalAreaSpatialRegularity PhysicalAreaFiberCalculus PhysicalAreaFiberVariation

structure Data (dim : ℕ) (center : PhysicalCenter) where
  normal : Vec (dim + 6) → Vec (dim + 6)
  tube : PhysicalSignedTube.SignedTube dim center normal
  bounds : ChamberBounds dim center
  model : FiberModel dim
  agrees : ModelAgrees model center

theorem measurable_derivative {space : Type*} [MeasurableSpace space] {field : ℝ → space → ℝ}
    {value : space → ℝ} (meas : ∀ᶠ step in 𝓝 (0 : ℝ), Measurable (field step))
    (deriv : ∀ point, HasDerivAt (fun step => field step point) (value point) 0) : Measurable value := by
  classical
  let rep (step : ℝ) := if Measurable (field step) then field step else 0
  have hm (step : ℝ) : Measurable (rep step) := by dsimp [rep]; split <;> first | assumption | exact measurable_zero
  apply measurable_of_tendsto_metrizable' (f := fun step point => step⁻¹ * (rep step point - field 0 point))
    (𝓝[≠] (0 : ℝ)) (fun step => measurable_const.mul ((hm step).sub meas.self_of_nhds))
  apply tendsto_pi_nhds.mpr
  intro point
  apply (deriv point).tendsto_slope_zero.congr'
  filter_upwards [meas.filter_mono nhdsWithin_le_nhds] with step hstep
  simp [rep, hstep, smul_eq_mul]

theorem chamberIntegral_congr {left right : Field ℝ}
    (equal : ∀ beta label, interior beta label → left beta label = right beta label) :
    chamberIntegral left = chamberIntegral right := by
  unfold chamberIntegral
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro beta hb
  exact setIntegral_congr_fun measurableSet_Ioo fun label hl => equal beta label ⟨hb, hl⟩

theorem differentiate_bounded {space : Type*} [MeasurableSpace space] {measure : Measure space} [IsFiniteMeasure measure]
    {field slope : ℝ → space → ℝ} {cap : ℝ} {region : Set ℝ} (hn : region ∈ 𝓝 (0 : ℝ))
    (hmeas : ∀ step ∈ region, Measurable (field step)) (hint : Integrable (field 0) measure)
    (hder : Measurable (slope 0)) (bound : ∀ step ∈ region, ∀ site, ‖slope step site‖ ≤ cap)
    (diff : ∀ step ∈ region, ∀ site, HasDerivAt (fun arg => field arg site) (slope step site) step) :
    HasDerivAt (fun step => ∫ site, field step site ∂measure) (∫ site, slope 0 site ∂measure) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := field) (F' := slope) (bound := fun _ => cap) hn
    (Filter.Eventually.mono hn fun t ht => (hmeas t ht).aestronglyMeasurable) hint hder.aestronglyMeasurable
    (ae_of_all _ fun site step hs => bound step hs site) (integrable_const cap)
    (ae_of_all _ fun site step hs => diff step hs site)).2

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter}

namespace Data

variable (data : Data dim center)

abbrev jet (site : Site) := jetMap data.tube data.model site
abbrev curv (site : Site) := restrictField data.model.curv site

def valAt (height : SignedHeight dim center) (site : Site) := areaRatio (data.curv site) (data.jet site height)
def firstAt (height direction : SignedHeight dim center) (site : Site) :=
  first (data.curv site) (data.jet site height) (data.jet site direction)
def secondAt (height left right : SignedHeight dim center) (site : Site) :=
  second (data.curv site) (data.jet site height) (data.jet site left) (data.jet site right)

def Short (height : SignedHeight dim center) := ∃ cap : ℝ, cap < 1 / 100000 ∧ ∀ site, |scalar height site| ≤ cap

theorem Short.bound {height : SignedHeight dim center} (small : Short height) (site : Site) :
    |scalar height site| ≤ 1 / 100000 := by obtain ⟨_, lt, le⟩ := small; exact (le site).trans lt.le

theorem jet_bound (height : SignedHeight dim center) : ∃ cap : ℝ, 0 ≤ cap ∧ ∀ site, ‖data.jet site height‖ ≤ cap := by
  obtain ⟨cap, bound⟩ := jet_bounded data.tube data.agrees height
  exact ⟨max 0 cap, le_max_left .., fun site => (bound site).trans (le_max_right ..)⟩

include data in
theorem short_near {height : SignedHeight dim center} (small : Short height) (direction : SignedHeight dim center) :
    ∀ᶠ step in 𝓝 (0 : ℝ), Short (height + step • direction) := by
  obtain ⟨cap, lt, le⟩ := small
  obtain ⟨bound, _, hbound⟩ := data.jet_bound direction
  have near : ∀ᶠ step in 𝓝 (0 : ℝ), cap + |step| * bound < 1 / 100000 := by
    apply (show Continuous (fun step : ℝ => cap + |step| * bound) by fun_prop).continuousAt.eventually_lt continuousAt_const
    simpa using lt
  filter_upwards [near] with step hstep
  refine ⟨_, hstep, fun site => ?_⟩
  change |scalar height site + step * scalar direction site| ≤ _
  have dirLe : |scalar direction site| ≤ bound := (norm_fst_le (data.jet site direction)).trans (hbound site)
  calc
    _ ≤ |scalar height site| + |step * scalar direction site| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul]; exact add_le_add (le site) (mul_le_mul_of_nonneg_left dirLe (abs_nonneg _))

include data in
theorem short_segment {height : SignedHeight dim center} (gate : Gate dim center height.val (1 / 2000))
    {scale : ℝ} (hs : scale ∈ Icc 0 1) : Short (scale • height) := by
  refine ⟨1 / 320000, by norm_num, fun site => ?_⟩
  change |scale * scalar height site| ≤ _
  rw [abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (scalar_short data.tube gate site)

theorem factors {height : SignedHeight dim center} (small : Short height) (site : Site) :
    ∀ index, parallelFactor (data.curv site) (data.jet site height).1 index ≠ 0 := fun index =>
  (parallelFactor_pos (curvature_entry_bound (fiber_caps data.agrees data.bounds site).1) (small.bound site) index).ne'

theorem ratio_meas {height : SignedHeight dim center} (small : Short height) : Measurable (data.valAt height) := by
  have identity : data.valAt height = (fun site : Site =>
      (physicalGeometry dim (displacedSection dim center height.val) site.1.1 site.1.2).density / density dim center site) := by
    funext site
    apply (eq_div_iff (density_pos data.bounds site).ne').mpr
    rw [mul_comm]
    exact ((data.agrees _ _ site.2).2.2.2 height (small.bound site)).1.symm
  rw [identity]
  exact (graph_density_continuous data.tube height).measurable.div (density_continuous data.bounds).measurable

theorem first_line_at {height : SignedHeight dim center} (direction : SignedHeight dim center) {step : ℝ}
    (small : Short (height + step • direction)) (site : Site) :
    HasDerivAt (fun arg : ℝ => data.valAt (height + arg • direction) site)
      (data.firstAt (height + step • direction) direction site) step := by
  have reg := data.factors small site
  simp only [map_add, map_smul] at reg
  simpa only [valAt, firstAt, map_add, map_smul] using first_line _ _ reg

theorem first_meas {height : SignedHeight dim center} (small : Short height) (direction : SignedHeight dim center) :
    Measurable (data.firstAt height direction) := by
  apply measurable_derivative (field := fun step => data.valAt (height + step • direction))
    ((data.short_near small direction).mono fun _ hs => data.ratio_meas hs)
  intro site
  simpa only [zero_smul, add_zero] using data.first_line_at direction (step := 0)
    (height := height) (by simpa using small) site

theorem second_meas {height : SignedHeight dim center} (small : Short height) (left right : SignedHeight dim center) :
    Measurable (data.secondAt height left right) := by
  apply measurable_derivative (field := fun step => data.firstAt (height + step • left) right)
    ((data.short_near small left).mono fun _ hs => data.first_meas hs right)
  intro site
  have diff := ((ratio_smooth (data.factors small site)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have line : HasDerivAt (fun step : ℝ => data.jet site height + step • data.jet site left) (data.jet site left) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (data.jet site left)).const_add (data.jet site height)
  have diff' := (ContinuousLinearMap.apply ℝ ℝ (data.jet site right)).hasFDerivAt.comp _ diff.hasFDerivAt
  have deriv := (show HasFDerivAt _ _ (data.jet site height + (0 : ℝ) • data.jet site left) by simpa using diff').comp_hasDerivAt 0 line
  simpa only [firstAt, secondAt, first, second, map_add, map_smul, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using deriv

theorem uniform_variation {height : SignedHeight dim center} (small : Short height) (test : SignedHeight dim center) :
    ∃ cap : ℝ, ∀ᶠ step in 𝓝 (0 : ℝ), ∀ site, ‖data.valAt (height + step • test) site‖ ≤ cap ∧
      ‖data.firstAt (height + step • test) test site‖ ≤ cap := by
  obtain ⟨baseBound, _, baseLe⟩ := data.jet_bound height
  obtain ⟨testBound, nonneg, testLe⟩ := data.jet_bound test
  obtain ⟨bound, hb, all⟩ := compact_bounds (dim + 4) (baseBound + testBound)
  refine ⟨max bound (bound * testBound), ?_⟩
  filter_upwards [data.short_near small test, (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)] with step shortStep hstep
  intro site
  have hj : ‖data.jet site (height + step • test)‖ ≤ baseBound + testBound := by
    rw [map_add, map_smul]
    apply (norm_add_le ..).trans (add_le_add (baseLe site) _)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hstep.1.le, hstep.2.le⟩)).trans (testLe site)
  obtain ⟨vBound, fBound, _⟩ := all (data.curv site) (data.jet site (height + step • test))
    (curvature_entry_bound (fiber_caps data.agrees data.bounds site).1) (shortStep.bound site) ((norm_snd_le _).trans hj)
  exact ⟨vBound.trans (le_max_left ..), ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul fBound (testLe site) (norm_nonneg _) hb)).trans (le_max_right ..)⟩

theorem graph_eq {height : SignedHeight dim center} (small : Short height) :
    graphArea dim center height.val = ∫ site, data.valAt height site ∂measure dim center := by
  let field : Field ℝ := fun beta label => areaRatio (data.model.curv beta label) (data.model.jet center height.val beta label)
  have equal : graphArea dim center height.val = weightedIntegral dim center field := by
    apply congrArg (calibration dim * ·)
    apply chamberIntegral_congr
    intro beta label member
    exact ((data.agrees beta label member).2.2.2 height (small.bound ⟨(beta,label), member⟩)).1
  rw [equal]
  obtain ⟨cap, hc⟩ := data.uniform_variation small 0
  apply weightedIntegral_eq data.bounds field (data.ratio_meas small)
  refine ⟨cap, fun site => ?_⟩
  change ‖data.valAt height site‖ ≤ cap
  simpa using (hc.self_of_nhds site).1

set_option maxHeartbeats 1200000 in
theorem first_area_eq {height : SignedHeight dim center} (small : Short height) (test : SignedHeight dim center) :
    firstArea dim center height.val test.val = ∫ site, data.firstAt height test site ∂measure dim center := by
  letI := finite_measure data.bounds
  obtain ⟨cap, hc⟩ := data.uniform_variation small test
  let neighborhood := {step : ℝ | Short (height + step • test) ∧ ∀ site, ‖data.firstAt (height + step • test) test site‖ ≤ cap}
  have hn : neighborhood ∈ 𝓝 (0 : ℝ) := (data.short_near small test).and (hc.mono fun _ h site => (h site).2)
  have baseShort : Short (height + (0 : ℝ) • test) := by simpa using small
  have baseInt : Integrable (data.valAt (height + (0 : ℝ) • test)) (measure dim center) :=
    bounded_integrable (data.ratio_meas baseShort) ⟨cap, fun site => (hc.self_of_nhds site).1⟩
  have calcDeriv := differentiate_bounded (measure := measure dim center) (cap := cap)
    (field := fun step => data.valAt (height + step • test))
    (slope := fun step => data.firstAt (height + step • test) test) hn
    (fun _ hs => data.ratio_meas hs.1) baseInt (data.first_meas baseShort test)
    (fun _ hs => hs.2) (fun _ hs => data.first_line_at test hs.1)
  have eq : (fun step : ℝ => graphArea dim center (height.val + step • test.val)) =ᶠ[𝓝 0]
      fun step => ∫ site, data.valAt (height + step • test) site ∂measure dim center := by
    filter_upwards [data.short_near small test] with step hs
    change graphArea dim center ((height + step • test : SignedHeight dim center).val) = _
    exact data.graph_eq (height := height + step • test) hs
  change deriv _ 0 = _
  simpa only [zero_smul, add_zero] using (calcDeriv.congr_of_eventuallyEq eq).deriv

end Data
end Cartan.PhysicalAreaVariationData
