import Cartan.Lib.MovingWindowForms

noncomputable section

open Set Real Filter MeasureTheory
open scoped ContDiff Topology NNReal

namespace Cartan.CylinderTestJets

abbrev Plane := ℝ × ℝ
abbrev Jet := Fin 3 → ℝ
abbrev width : ℝ := π / 6
abbrev strip : Set Plane := (univ : Set ℝ) ×ˢ Ioo 0 width
def stripMeasure : Measure Plane := volume.prod (volume.restrict (Ioo 0 width))

theorem stripMeasure_eq : stripMeasure = volume.restrict strip := by
  simpa [stripMeasure, Measure.volume_eq_prod ℝ ℝ] using
    (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := volume) univ (Ioo 0 width))

theorem ae_mem_strip : ∀ᵐ p ∂stripMeasure, p ∈ strip := by
  rw [stripMeasure_eq]
  exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)

def jet (height : Plane → ℝ) (p : Plane) : Jet :=
  ![height p, deriv (fun x => height (x, p.2)) p.1, deriv (fun z => height (p.1, z)) p.2]

theorem jet_eq {height : Plane → ℝ} {p : Plane} (hd : DifferentiableAt ℝ height p) :
    jet height p = ![height p, fderiv ℝ height p (1,0), fderiv ℝ height p (0,1)] := by
  have hx := hd.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hz := hd.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simp only [Function.comp_def, id_eq] at hx hz
  rw [jet, hx.deriv, hz.deriv]

theorem jet_germ {height test : Plane → ℝ} {p : Plane} (he : height =ᶠ[𝓝 p] test) :
    jet height p = jet test p := by
  have hx := he.comp_tendsto ((continuous_id.prodMk (continuous_const (y := p.2))).tendsto p.1)
  have hz := he.comp_tendsto (((continuous_const (y := p.1)).prodMk continuous_id).tendsto p.2)
  simp only [Function.comp_def, id_eq] at hx hz
  rw [jet, jet, he.self_of_nhds, hx.deriv_eq, hz.deriv_eq]

theorem jet_sum {dim : ℕ} (basis : Fin dim → Plane → ℝ) (coeff : Fin dim → ℝ) {p : Plane}
    (hd : ∀ i, DifferentiableAt ℝ (basis i) p) :
    jet (∑ i, coeff i • basis i) p = ∑ i, coeff i • jet (basis i) p := by
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hd i).hasFDerivAt.const_smul (coeff i))
  rw [jet_eq h.differentiableAt, h.fderiv]
  simp_rw [jet_eq (hd _)]
  ext i
  fin_cases i <;> simp [Finset.sum_apply]

theorem jet_smul (c : ℝ) (height : Plane → ℝ) (p : Plane) :
    jet (c • height) p = c • jet height p := by
  unfold jet
  simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  ext i; fin_cases i <;> rfl

theorem jet_measurable {height : Plane → ℝ} (hc : Continuous height)
    (hd : ∀ᵐ p ∂stripMeasure, DifferentiableAt ℝ height p) :
    AEMeasurable (jet height) stripMeasure := by
  let jets := fun p : Plane => ![height p, fderiv ℝ height p (1,0), fderiv ℝ height p (0,1)]
  have hm : Measurable jets := by
    apply measurable_pi_lambda
    intro i; fin_cases i
    · exact hc.measurable
    · exact ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Plane)).continuous.measurable.comp (measurable_fderiv ℝ height))
    · exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Plane)).continuous.measurable.comp (measurable_fderiv ℝ height))
  exact hm.aemeasurable.congr ((hd.mono fun p hp => (jet_eq hp).symm))

theorem lipschitz_properties (test : MovingWindowForms.lipschitzTests) :
    (∃ bound : ℝ≥0, LipschitzWith bound test.val) ∧ HasCompactSupport test.val ∧ ∀ x, test.val (x,0) = 0 := by
  refine Submodule.span_induction (p := fun f _ => (∃ bound : ℝ≥0, LipschitzWith bound f) ∧
    HasCompactSupport f ∧ ∀ x : ℝ, f (x,0) = 0) (fun _ h => h) ?_ ?_ ?_ test.property
  · exact ⟨⟨0, LipschitzWith.const 0⟩, HasCompactSupport.zero, fun _ => rfl⟩
  · rintro f g _ _ ⟨⟨b, hb⟩, hf, hsf⟩ ⟨⟨c, hc⟩, hg, hsg⟩
    exact ⟨⟨_, hb.add hc⟩, hf.add hg, fun x => by simp [hsf, hsg]⟩
  · rintro c f _ ⟨⟨b, hb⟩, hf, hs⟩
    exact ⟨⟨_, (lipschitzWith_smul c).comp hb⟩, hf.smul_left, fun x => by simp [hs]⟩

def density (moving : MovingData) (param shift : ℝ) (p : Plane) (j : Jet) : ℝ :=
  MovingWindowForms.radialMass param p.1 * cos (3 * p.2) *
    (shiftedForm moving param shift p.1 p.2).eval ![timeRate param p.1 * j 1, j 2] (j 0)

def normalized (moving : MovingData) (param shift : ℝ) (height : Plane → ℝ) : ℝ :=
  ∫ x : ℝ, MovingWindowForms.sliceValue moving param shift height x

theorem continuous_eval (form : Form) : Continuous (fun pair : Coords 2 × ℝ => form.eval pair.1 pair.2) := by
  unfold Form.eval quadratic dotProduct Matrix.mulVec
  fun_prop

theorem density_continuous (moving : MovingData) (param shift : ℝ) (p : Plane) :
    Continuous (density moving param shift p) := by
  apply continuous_const.mul
  apply (continuous_eval (shiftedForm moving param shift p.1 p.2)).comp
    (f := fun j : Jet => (![timeRate param p.1 * j 1, j 2], j 0))
  apply Continuous.prodMk _ (continuous_apply 0)
  apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

theorem rate_continuous (param : ℝ) : Continuous (timeRate param) := by
  unfold timeRate; fun_prop (disch := intros; positivity)

theorem mass_continuous {param : ℝ} (hp : 0 ≤ param) : Continuous (MovingWindowForms.radialMass param) := by
  unfold MovingWindowForms.radialMass
  apply Continuous.div _ (rate_continuous _) (fun x => ?_)
  · unfold timeWeight
    split_ifs
    · fun_prop
    · apply Continuous.mul (by fun_prop)
      apply Continuous.rpow_const (by fun_prop)
      intro x; left; positivity
  · unfold timeRate; positivity

theorem density_measurable {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param)
    (control : MovingWindowForms.coefficientControl moving param shift) {j : Plane → Jet}
    (hj : AEMeasurable j stripMeasure) : AEStronglyMeasurable (fun p => density moving param shift p (j p)) stripMeasure := by
  classical
  let field := fun v : Coords 2 × ℝ => strip.piecewise (fun p : Plane =>
    (shiftedForm moving param shift p.1 p.2).eval v.1 v.2) (fun _ => (0 : ℝ))
  have hs : MeasurableSet strip := MeasurableSet.univ.prod measurableSet_Ioo
  have hfield : Measurable (Function.uncurry field) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro p; by_cases h : p ∈ strip
      · simpa [field, h] using (continuous_eval (shiftedForm moving param shift p.1 p.2))
      · simp [field, h, continuous_const]
    · intro v
      exact (control.1 v.1 v.2).measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hs
  have hrate := ((rate_continuous param).comp continuous_fst).measurable.aemeasurable (μ := stripMeasure)
  have proj (i : Fin 3) := (measurable_pi_apply i).comp_aemeasurable hj
  have hv : AEMeasurable (fun p : Plane => ![timeRate param p.1 * j p 1, j p 2]) stripMeasure := by
    apply aemeasurable_pi_lambda; intro i; fin_cases i
    · exact hrate.mul (proj 1)
    · exact proj 2
  have hh := hfield.comp_aemeasurable ((hv.prodMk (proj 0)).prodMk aemeasurable_id)
  have hw : Measurable (fun p : Plane => MovingWindowForms.radialMass param p.1 * cos (3*p.2)) :=
    ((mass_continuous hp).comp continuous_fst).measurable.mul (by fun_prop)
  apply (hw.aemeasurable.mul hh).aestronglyMeasurable.congr
  filter_upwards [ae_mem_strip] with p h using by simp [density, field, Function.uncurry, h]

private theorem slice_eq (moving : MovingData) (param shift : ℝ) (height : Plane → ℝ) (x : ℝ) :
    MovingWindowForms.sliceValue moving param shift height x =
      ∫ z in (0 : ℝ)..width, density moving param shift (x,z) (jet height (x,z)) := by
  simp [MovingWindowForms.sliceValue, density, jet, derivAxis]

theorem normalized_eq_integral {moving : MovingData} {param shift : ℝ} {height : Plane → ℝ}
    (hi : Integrable (fun p => density moving param shift p (jet height p)) stripMeasure) :
    normalized moving param shift height = ∫ p, density moving param shift p (jet height p) ∂stripMeasure := by
  rw [stripMeasure, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [slice_eq, intervalIntegral.integral_of_le (by positivity : 0 ≤ width)]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm

theorem shifted_eq (moving : MovingData) (param shift : ℝ) (test : Folded.chamberTests) :
    Folded.shiftedIntegral moving param shift test = 3 * normalized moving param shift test.val := by
  unfold normalized Folded.shiftedIntegral MovingWindowForms.sliceValue MovingWindowForms.radialMass
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards [] with x
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro z _; ring

private theorem density_smul (moving : MovingData) (param shift : ℝ) (p : Plane) (j : Jet) (c : ℝ) :
    density moving param shift p (c • j) = c ^ 2 * density moving param shift p j := by
  simp [density, Form.eval, quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

theorem normalized_smul (moving : MovingData) (param shift c : ℝ) (height : Plane → ℝ) :
    normalized moving param shift (c • height) = c ^ 2 * normalized moving param shift height := by
  unfold normalized
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards [] with x
  rw [slice_eq, slice_eq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro z _
  simp only [jet_smul, density_smul]

end Cartan.CylinderTestJets
