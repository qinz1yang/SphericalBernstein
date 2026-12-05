import Cartan.Lib.PhysicalAreaAveragedFiber
import Cartan.Lib.PhysicalAreaEnergyIntegrals

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Interval

namespace Cartan.PhysicalAreaIntegratedHessian

open PhysicalAreaChamberJets PhysicalAreaChamberMeasure PhysicalDistanceMassForms PhysicalDistanceHomotopy
open PhysicalAreaSpatialRegularity PhysicalAreaFiberCalculus PhysicalAreaFiberVariation PhysicalAreaAveragedFiber
open PhysicalAreaVariationData PhysicalAreaEnergyIntegrals

theorem measurable_average {space : Type*} [MeasurableSpace space] (field : ℝ → space → ℝ)
    (cont : ∀ site, ContinuousOn (fun t => field t site) (Icc 0 1))
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (field t)) :
    Measurable (fun site => ∫ t in (0 : ℝ)..1, field t site) := by
  let clip (t : ℝ) := max 0 (min t 1)
  have member (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  have joint := measurable_uncurry_of_continuous_of_measurable (u := fun t site => field (clip t) site)
    (fun site => (cont site).comp_continuous (by unfold clip; fun_prop) member) (fun t => meas _ (member t))
  have product : Measurable (fun p : space × ℝ => field (clip p.2) p.1) := joint.comp measurable_swap
  have checked := product.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ).restrict (Ioc 0 1))
  have equal (site : space) : (∫ t in (0 : ℝ)..1, field t site) = ∫ t in Ioc 0 1, field (clip t) site := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [clip, min_eq_left ht.2, max_eq_right ht.1.le]
  simpa only [equal] using checked.measurable

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} (data : Data dim center)

def entry (height left right : SignedHeight dim center) (site : Site) :=
  average (data.curv site) (data.jet site height) (data.jet site left) (data.jet site right)

variable {height : SignedHeight dim center} (gate : Gate dim center height.val (1 / 2000))

include gate in
theorem segment_regular (site : Site) : RegularSegment (data.curv site) (data.jet site height) := by
  intro scale hs
  simpa only [map_smul] using data.factors (data.short_segment gate hs) site

include gate in
theorem entry_meas (left right : SignedHeight dim center) : Measurable (entry data height left right) := by
  have same (site : Site) : entry data height left right site =
      ∫ scale in (0 : ℝ)..1, data.secondAt (scale • height) left right site := by
    simpa only [entry, Data.secondAt, map_smul] using average_apply (segment_regular data gate site) (data.jet site left) (data.jet site right)
  simp_rw [show entry data height left right = _ from funext same]
  apply measurable_average
  · intro site
    simpa only [uIcc_of_le zero_le_one, Data.secondAt, map_smul] using along_apply (segment_regular data gate site) (data.jet site left) (data.jet site right)
  · intro scale hs
    exact data.second_meas (data.short_segment gate hs) left right

include gate in
theorem entry_integrable (left right : SignedHeight dim center) : Integrable (entry data height left right) (measure dim center) := by
  letI := finite_measure data.bounds
  obtain ⟨cap, _, heightLe⟩ := data.jet_bound height
  obtain ⟨lc, _, leftLe⟩ := data.jet_bound left
  obtain ⟨rc, _, rightLe⟩ := data.jet_bound right
  obtain ⟨bound, nonneg, control⟩ := compact_bounds (dim + 4) cap
  apply bounded_integrable (entry_meas data gate left right)
  refine ⟨bound * lc * rc, fun site => ?_⟩
  have rate (scale : ℝ) (hs : scale ∈ Ι (0 : ℝ) 1) : ‖secondMap (data.curv site, scale • data.jet site height)‖ ≤ bound := by
    rw [uIoc_of_le zero_le_one] at hs
    have short := (data.short_segment gate ⟨hs.1.le, hs.2⟩).bound site
    have slope : ‖(scale • data.jet site height).2‖ ≤ cap := by
      rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ((norm_snd_le _).trans (heightLe site))
    exact (control _ _ (curvature_entry_bound (fiber_caps data.agrees data.bounds site).1) short slope).2.2
  have op : ‖average (data.curv site) (data.jet site height)‖ ≤ bound := by
    simpa only [PhysicalAreaAveragedFiber.average, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := bound)
        (f := fun scale : ℝ => secondMap (data.curv site, scale • data.jet site height)) rate
  have lcPos := (norm_nonneg _).trans (leftLe site)
  have firstBound := (ContinuousLinearMap.le_opNorm (average (data.curv site) (data.jet site height)) (data.jet site left)).trans
    (mul_le_mul op (leftLe site) (norm_nonneg _) nonneg)
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul firstBound (rightLe site) (norm_nonneg _) (mul_nonneg nonneg lcPos))

def pairing (height left right : SignedHeight dim center) := ∫ site, entry data height left right site ∂measure dim center

include gate in
theorem pairing_symm (left right : SignedHeight dim center) : pairing data height left right = pairing data height right left :=
  integral_congr_ae (ae_of_all _ fun site => average_symm (segment_regular data gate site) _ _)

def form : SignedHeight dim center →ₗ[ℝ] SignedHeight dim center →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pairing data height) (by
    intro left more right
    simp only [pairing, entry, map_add, ContinuousLinearMap.add_apply]
    exact integral_add (entry_integrable data gate left right) (entry_integrable data gate more right)) (by
    intro scale left right
    simp only [pairing, entry, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, integral_const_mul]) (by
    intro left right more
    simp only [pairing, entry, map_add]
    exact integral_add (entry_integrable data gate left right) (entry_integrable data gate left more)) (by
    intro scale left right
    simp only [pairing, entry, map_smul, smul_eq_mul, integral_const_mul])

theorem integrate_error {space : Type*} [MeasurableSpace space] {μ : Measure space} {field gradient potential : space → ℝ}
    (hf : Integrable field μ) (hg : Integrable gradient μ) (hp : Integrable potential μ)
    (le : ∀ x, |field x - (gradient x - potential x)| ≤ (gradient x + potential x) / 256) :
    |(∫ x, field x ∂μ) - ((∫ x, gradient x ∂μ) - ∫ x, potential x ∂μ)| ≤
      ((∫ x, gradient x ∂μ) + ∫ x, potential x ∂μ) / 256 := by
  have bound := norm_integral_le_of_norm_le (μ := μ) ((hg.add hp).div_const 256)
    (f := fun x => field x - (gradient x - potential x)) (ae_of_all _ le)
  have subInt : Integrable (fun x => gradient x - potential x) μ := hg.sub hp
  simpa only [Real.norm_eq_abs, Pi.add_apply, integral_sub hf subInt, integral_sub hg hp,
    integral_div, integral_add hg hp] using bound

include gate in
theorem diagonal (size_min : 8 ≤ dim + 4) (estimates : HasFiberEstimates (dim + 4)) (test : SignedHeight dim center) :
    |pairing data height test test - (gradientEnergy test - potentialEnergy test)| ≤ (gradientEnergy test + potentialEnergy test) / 256 := by
  letI := finite_measure data.bounds
  obtain ⟨gradEq, potEq⟩ := energy_integrals data test
  rw [gradEq, potEq]
  apply integrate_error (entry_integrable data gate test test)
    (bounded_integrable (dirichlet_good data test).meas (dirichlet_good data test).bound)
    (bounded_integrable (potential_good data test).meas (potential_good data test).bound)
  intro site
  obtain ⟨pc, tc⟩ := fiber_caps data.agrees data.bounds site
  have short := scalar_short data.tube gate site
  have gauge := ((data.agrees _ _ site.2).2.2.2 height (short.trans (by norm_num))).2.symm.trans_le (gate.2 _ _ site.2)
  have result := average_diagonal (segment_regular data gate site) size_min estimates pc tc short gauge (data.jet site test)
  simpa only [entry, dirichlet_eq, potential_eq] using result

include gate in
theorem residual (time : Icc (0 : ℝ) 1) (solves : Solves dim center (time : ℝ) height.val) (test : SignedHeight dim center) :
    pairing data height height test = (time : ℝ) * traceLoad test := by
  letI := finite_measure data.bounds
  have start : Data.Short (0 : SignedHeight dim center) := by simpa only [zero_smul] using data.short_segment gate (scale := 0) ⟨le_rfl, zero_le_one⟩
  have finish : Data.Short height := by simpa only [one_smul] using data.short_segment gate (scale := 1) ⟨zero_le_one, le_rfl⟩
  have firstInt (base : SignedHeight dim center) (small : Data.Short base) : Integrable (data.firstAt base test) (measure dim center) := by
    obtain ⟨cap, hc⟩ := data.uniform_variation small test
    exact bounded_integrable (data.first_meas small test) ⟨cap, fun site => by simpa only [zero_smul, add_zero] using (hc.self_of_nhds site).2⟩
  have moment (site : Site) : data.firstAt 0 test site = -(trace dim center site * scalar test site) := by
    simp only [Data.firstAt, map_zero, first_zero, neg_mul]
    exact congrArg (fun h => -(h * scalar test site)) (data.agrees _ _ site.2).2.1
  have baseEq : firstArea dim center 0 test.val = -traceLoad test := by
    rw [trace_integral data]
    change firstArea dim center (0 : SignedHeight dim center).val test.val = _
    rw [data.first_area_eq start test, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ moment)
  have sol := (solves.2 test.val test.property).deriv
  change firstArea dim center height.val test.val = (1 - (time : ℝ)) * firstArea dim center 0 test.val at sol
  calc
    pairing data height height test = ∫ site, data.firstAt height test site - data.firstAt 0 test site ∂measure dim center := by
      apply integral_congr_ae
      apply ae_of_all
      intro site
      simpa only [entry, Data.firstAt, map_zero] using average_height (segment_regular data gate site) (data.jet site test)
    _ = firstArea dim center height.val test.val - firstArea dim center 0 test.val := by
      rw [integral_sub (firstInt _ finish) (firstInt _ start), ← data.first_area_eq finish test, ← data.first_area_eq start test]
      rfl
    _ = _ := by rw [sol, baseEq]; ring

end Cartan.PhysicalAreaIntegratedHessian
