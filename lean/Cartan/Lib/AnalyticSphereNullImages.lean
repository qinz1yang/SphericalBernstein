import Cartan.Defs

noncomputable section

open Set MeasureTheory MeasureTheory.Measure Filter Manifold
open scoped ContDiff Manifold MeasureTheory Topology

namespace Cartan.AnalyticSphereNullImages

theorem flat_zero_mass {dim : ℕ} {field : Vec dim → ℝ} (regular : ContDiff ℝ ω field)
    {witness : Vec dim} (nonzero : field witness ≠ 0) :
    μH[(dim : ℝ)] {point | field point = 0} = 0 := by
  let mass := (μH[(Module.finrank ℝ (Vec dim) : ℝ)] : Measure (Vec dim))
  let line := fun (point : Vec dim) (scale : ℝ) => scale • (point - witness) + witness
  have sections (point : Vec dim) : ∀ᵐ scale : ℝ, field (line point scale) ≠ 0 := by
    have ray : ContDiff ℝ ω (fun scale => line point scale) :=
      (contDiff_id.smul contDiff_const).add contDiff_const
    have analytic := (regular.comp ray).analyticOnNhd (s := (univ : Set ℝ))
    have outside := analytic.preimage_zero_mem_codiscreteWithin (x := 0)
      (by simpa [line] using nonzero) (mem_univ _) isConnected_univ
    have eventual := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ))
      MeasurableSet.univ outside
    rw [Measure.restrict_univ] at eventual
    exact eventual
  have measurable : MeasurableSet {pair : Vec dim × ℝ | field (line pair.1 pair.2) ≠ 0} := by
    apply IsOpen.measurableSet
    exact isOpen_ne.preimage (regular.continuous.comp
      ((continuous_snd.smul (continuous_fst.sub continuous_const)).add continuous_const))
  obtain ⟨scale, good, away⟩ := (((ae_ae_comm (μ := mass) (ν := volume) measurable).mp
    (ae_of_all _ sections)).and (volume.ae_ne (0 : ℝ))).exists
  have zero : mass (AffineMap.homothety witness scale ⁻¹' {point | field point = 0}) = 0 := by
    simpa only [ae_iff, not_ne_iff, preimage_setOf_eq, AffineMap.homothety_apply,
      vsub_eq_sub, vadd_eq_add, line] using good
  change μH[(Module.finrank ℝ (Vec dim) : ℝ)] _ = 0 at zero
  rw [hausdorffMeasure_homothety_preimage (by positivity) _ away] at zero
  simpa [finrank_euclideanSpace_fin, NNReal.smul_def, ENNReal.smul_def, away] using zero

theorem sphere_zero_image {dim amb : ℕ} (positive : 0 < dim)
    {field : Vec (dim + 1) → ℝ} (regular : ContDiff ℝ ω field)
    {witness : Sphere dim} (nonzero : field witness.val ≠ 0)
    {plot : Sphere dim → Vec amb} (smooth : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec amb) 1 plot) :
    μH[(dim : ℝ)] (plot '' {point | field point.val = 0}) = 0 := by
  letI : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨finrank_euclideanSpace_fin⟩
  let chart := chartAt (Vec dim) witness
  have target : chart.target = univ := stereographic'_target _
  have invSmooth : ContMDiff 𝓘(ℝ, Vec dim) (𝓡 dim) ω chart.symm := by
    apply contMDiffOn_univ.mp
    rw [← target]
    exact contMDiffOn_chart_symm
  have coordRegular : ContDiff ℝ ω (fun pos => field (chart.symm pos).val) :=
    regular.comp (contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp invSmooth))
  have witness_mem : witness ∈ chart.source := mem_chart_source _ _
  have zero := flat_zero_mass (witness := chart witness) coordRegular (by
    simpa only [chart.left_inv witness_mem] using nonzero)
  have coordSmooth : Differentiable ℝ (plot ∘ chart.symm) :=
    (contMDiff_iff_contDiff.mp (smooth.comp (invSmooth.of_le le_top))).differentiable (by decide)
  have imageZero := coordSmooth.differentiableOn.hausdorffMeasure_image_eq_zero
    (by positivity : 0 ≤ (dim : ℝ)) zero
  haveI := nullSingletonClass_hausdorff (Vec amb) (Nat.cast_pos.mpr positive : 0 < (dim : ℝ))
  apply measure_mono_null _ (measure_union_null imageZero (measure_singleton (plot (-witness))))
  rintro _ ⟨point, member, rfl⟩
  by_cases present : point ∈ chart.source
  · exact Or.inl ⟨chart point, by simpa only [mem_setOf_eq, chart.left_inv present] using member,
      by simp only [Function.comp_apply, chart.left_inv present]⟩
  · have source : chart.source = {-witness}ᶜ := stereographic'_source _
    simp only [source, mem_compl_iff, mem_singleton_iff, not_not] at present
    exact Or.inr (by rw [present]; rfl)

end Cartan.AnalyticSphereNullImages
