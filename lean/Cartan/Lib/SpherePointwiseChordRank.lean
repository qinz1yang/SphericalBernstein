import Cartan.Lib.RoundSphereFlow

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.SpherePointwiseChordRank

variable {domain firstSpace secondSpace : Type*} [NormedAddCommGroup domain] [NormedSpace ℝ domain]
  [NormedAddCommGroup firstSpace] [NormedSpace ℝ firstSpace]
  [NormedAddCommGroup secondSpace] [NormedSpace ℝ secondSpace]

theorem differential_bound {first : domain → firstSpace} {second : domain → secondSpace}
    {point : domain} {bound : ℝ} (firstDiff : DifferentiableAt ℝ first point)
    (secondDiff : DifferentiableAt ℝ second point)
    (compare : ∀ᶠ arg in 𝓝 point, dist (first arg) (first point) ≤ bound * dist (second arg) (second point))
    (velocity : domain) : ‖fderiv ℝ first point velocity‖ ≤ bound * ‖fderiv ℝ second point velocity‖ := by
  let line := fun step : ℝ => point + step • velocity
  have path : HasDerivAt line velocity 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const velocity).const_add point
  have base : line 0 = point := by simp [line]
  have left := (firstDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) path base.symm)
  have right := (secondDiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) path base.symm)
  apply le_of_tendsto_of_tendsto left.tendsto_slope.norm (tendsto_const_nhds.mul right.tendsto_slope.norm)
  have near : Tendsto line (𝓝[≠] 0) (𝓝 point) := base ▸ path.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [near compare] with step atStep
  simp only [slope, Function.comp_apply, base, sub_zero, vsub_eq_sub, norm_smul, ← dist_eq_norm]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left atStep (norm_nonneg step⁻¹)

theorem injective_mfderiv_of_chords {dim ambient : ℕ} {lift : Sphere dim → Sphere ambient}
    {point : Sphere dim} (smooth : MDifferentiableAt (𝓡 dim) (𝓡 ambient) lift point) {bound : ℝ}
    (compare : ∀ᶠ arg in 𝓝 point, dist arg point ≤ bound * dist (lift arg) (lift point)) :
    Function.Injective (mfderiv (𝓡 dim) (𝓡 ambient) lift point) := by
  let chart := chartAt (Vec dim) point
  let site := chart point
  have memSource : point ∈ chart.source := mem_chart_source _ _
  have member : site ∈ chart.target := chart.map_source memSource
  have center : chart.symm site = point := chart.left_inv memSource
  let first : Vec dim → Vec (dim + 1) := Subtype.val ∘ chart.symm
  let second : Vec dim → Vec (ambient + 1) := Subtype.val ∘ lift ∘ chart.symm
  have chartDiff : MDifferentiableAt (𝓡 dim) (𝓡 dim) chart.symm site :=
    (mdifferentiable_chart (I := 𝓡 dim) point).symm.mdifferentiableAt member
  have firstCoe : MDifferentiableAt (𝓡 dim) 𝓘(ℝ, Vec (dim + 1)) Subtype.val (chart.symm site) :=
    (contMDiff_coe_sphere (n := dim) (E := Vec (dim+1)) (m := (1 : WithTop ℕ∞))).contMDiffAt.mdifferentiableAt one_ne_zero
  have secondCoe : MDifferentiableAt (𝓡 ambient) 𝓘(ℝ, Vec (ambient + 1)) Subtype.val (lift (chart.symm site)) :=
    (contMDiff_coe_sphere (n := ambient) (E := Vec (ambient+1)) (m := (1 : WithTop ℕ∞))).contMDiffAt.mdifferentiableAt one_ne_zero
  have liftDiff : MDifferentiableAt (𝓡 dim) (𝓡 ambient) lift (chart.symm site) := center ▸ smooth
  have firstDiff : DifferentiableAt ℝ first site := (firstCoe.comp site chartDiff).differentiableAt
  have secondDiff : DifferentiableAt ℝ second site := (secondCoe.comp site (liftDiff.comp site chartDiff)).differentiableAt
  have inverseNear : Tendsto chart.symm (𝓝 site) (𝓝 point) := center ▸ chartDiff.continuousAt.tendsto
  have localBound : ∀ᶠ arg in 𝓝 site, dist (first arg) (first site) ≤ bound * dist (second arg) (second site) := by
    filter_upwards [inverseNear.eventually compare] with arg harg
    simpa only [first, second, Function.comp_apply, center, Subtype.dist_eq] using harg
  have firstFormula : fderiv ℝ first site = _ := (show fderiv ℝ first site = mfderiv (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) first site by rw [mfderiv_eq_fderiv]; rfl).trans (mfderiv_comp site firstCoe chartDiff)
  have secondFormula : fderiv ℝ second site = _ := (show fderiv ℝ second site = mfderiv (𝓡 dim) 𝓘(ℝ, Vec (ambient+1)) second site by rw [mfderiv_eq_fderiv]; rfl).trans (mfderiv_comp site secondCoe (liftDiff.comp site chartDiff))
  rw [mfderiv_comp site liftDiff chartDiff] at secondFormula
  rw [← center]
  intro velocity other equal
  obtain ⟨before, eqBefore⟩ := (mdifferentiable_chart (I := 𝓡 dim) point).symm.mfderiv_surjective member (velocity - other)
  have control := differential_bound firstDiff secondDiff localBound before
  have vanishRight : fderiv ℝ second site before = 0 := by
    rw [secondFormula]
    change mfderiv (𝓡 ambient) 𝓘(ℝ, Vec (ambient+1)) Subtype.val _ (mfderiv (𝓡 dim) (𝓡 ambient) lift _
      (mfderiv (𝓡 dim) (𝓡 dim) chart.symm site before)) = 0
    rw [eqBefore, map_sub, equal, sub_self, map_zero]
  rw [vanishRight, norm_zero, mul_zero] at control
  have vanish := norm_le_zero_iff.mp control
  rw [firstFormula] at vanish
  change mfderiv (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) Subtype.val _ (mfderiv (𝓡 dim) (𝓡 dim) chart.symm site before) = 0 at vanish
  rw [eqBefore, map_sub] at vanish
  exact (injective_mvfderiv_subtypeVal_sphere (n := dim) (chart.symm site)) (sub_eq_zero.mp vanish)

end Cartan.SpherePointwiseChordRank
