import Cartan.Lib.RoundSignedJacobiVariationalForm
import Cartan.Lib.RoundSignedJacobiEnergyLimit
import Cartan.Proof.coercive_form_riesz_test_sequence

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Cartan.RoundSignedJacobiShiftedSolve

open FoldedGateNormalChart SignedNormalHolderChart PhysicalHessianEnergyCore
open RoundSignedJacobiVariationalForm RoundSignedJacobiWeakAction RoundSignedJacobiProjectedTest
open PhysicalSchauderAtlas (ball)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {collar : Collar dim surface} {time : unitInterval}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

theorem load_bound (atlas : ChartAtlas surface) (load : collar.sections 0) :
    ∃ bound ≥ 0, ∀ test : collar.sections 2, (pair atlas collar 0 2 load test) ^ 2 ≤ bound * energy test := by
  let product := pair atlas collar 0 0
  have pos (field : collar.sections 0) : 0 ≤ product field field := integral_nonneg fun _ => mul_self_nonneg _
  have comm (left right : collar.sections 0) : product left right = product right left := by
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_comm _ _
  refine ⟨product load load, pos load, fun test => ?_⟩
  let low := RoundSignedJacobiFredholm.inclusion collar test
  have quad (scalar : ℝ) : 0 ≤ product low low * (scalar * scalar) + (2 * product load low) * scalar + product load load := by
    have h := pos (load + scalar • low)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, comm low load] at h
    linarith only [h]
  have disc := discrim_le_zero quad
  unfold discrim at disc
  have bound : (product load low) ^ 2 ≤ product load load * product low low := by linarith only [disc]
  have massLe : product low low ≤ energy test := by
    change (∫ point in carrier surface, collar.rep test point * collar.rep test point ∂haus dim) ≤ _
    apply setIntegral_mono_on (integrable atlas ((rep_regular test).continuous.continuousOn.mul (rep_regular test).continuous.continuousOn))
      (integrable atlas (SchauderIntrinsicEnergyDensity.surfaceDensity_continuousOn atlas (rep_regular test)))
      (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).measurableSet
    intro point _
    exact (sq (collar.rep test point)).ge.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact bound.trans (mul_le_mul_of_nonneg_left massLe (pos load))

theorem chart_restriction (atlas : ChartAtlas surface) (index : Fin atlas.count) :
    ∃ bound > 0, ∀ height : collar.sections 2, ballEnergy 2 (collar.rep height ∘ (atlas.patch index).chart) ≤ bound * energy height := by
  let patch := atlas.patch index
  obtain ⟨lower, upper, positive, _, estimate⟩ := SchauderPatchIntrinsicEnergy.energy_comparison atlas patch
  refine ⟨lower⁻¹, inv_pos.mpr positive, fun height => ?_⟩
  have inside : patch.chart '' ball (dim + 4) 2 ⊆ carrier surface := image_subset_iff.mpr fun _ h =>
    SchauderShortGraphPatchGeometry.chart_mem patch (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) h)
  have bigger := setIntegral_mono_set (integrable atlas (SchauderIntrinsicEnergyDensity.surfaceDensity_continuousOn atlas (rep_regular height)))
    (ae_of_all _ (SchauderIntrinsicEnergyDensity.surfaceDensity_nonneg _ _)) (Eventually.of_forall inside)
  have le : lower * ballEnergy 2 (collar.rep height ∘ patch.chart) ≤ energy height := ((estimate (rep_regular height) 2 le_rfl).1).trans bigger
  simpa only [← mul_assoc, inv_mul_cancel₀ positive.ne', one_mul] using mul_le_mul_of_nonneg_left le (inv_pos.mpr positive).le

theorem large_shift_surjective (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) (lowerBound : ℝ) :
    ∃ mass > lowerBound, Function.Surjective (shifted operator mass) := by
  obtain ⟨atlas⟩ := RoundRegularSchauderAtlas.exists_atlas (RoundVar.inSpace_isCompact signed.closed.2.1) signed.closed.2.2
  obtain ⟨coeff⟩ := bounded_potential signed forceSmooth time
  let mass := max lowerBound coeff.bound + 1
  have large : coeff.bound + 1 ≤ mass := add_le_add (le_max_right lowerBound coeff.bound) le_rfl
  obtain ⟨symmetric, lower⟩ := symmetric_coercive signed action atlas coeff large
  refine ⟨mass, (le_max_left ..).trans_lt (lt_add_one _), fun load => ?_⟩
  let bilinear := form atlas operator mass
  let diagonal := fun field => bilinear field field
  let forcing := -(pair atlas collar 0 2 load)
  have nonneg (field) : 0 ≤ diagonal field := (integral_nonneg (SchauderIntrinsicEnergyDensity.surfaceDensity_nonneg _ _)).trans (lower field)
  obtain ⟨bound, boundNN, estimate⟩ := load_bound atlas load
  obtain ⟨sequence, cauchy, tests, _⟩ := Proof.coercive_form_riesz_test_sequence (collar.sections 2) diagonal bilinear forcing nonneg symmetric
    ⟨1, 1, zero_lt_one, zero_lt_one, fun field => by simp [diagonal]⟩
    ⟨bound, boundNN, fun field => by
      change (- (pair atlas collar 0 2 load field)) ^ 2 ≤ _
      rw [neg_sq]
      exact (estimate field).trans (mul_le_mul_of_nonneg_left (lower field) boundNN)⟩
  apply RoundSignedJacobiEnergyLimit.solve_of_tested_sequence signed forceSmooth action atlas mass load sequence
  · intro index tolerance pos
    obtain ⟨cap, capPos, capBound⟩ := chart_restriction (collar := collar) atlas index
    obtain ⟨start, small⟩ := cauchy (tolerance / cap) (div_pos pos capPos)
    refine ⟨start, fun first hf second hs => ?_⟩
    let diff := sequence first - sequence second
    calc
      _ ≤ cap * energy diff := capBound diff
      _ ≤ cap * diagonal diff := mul_le_mul_of_nonneg_left (lower diff) capPos.le
      _ < cap * (tolerance / cap) := mul_lt_mul_of_pos_left (small first hf second hs) capPos
      _ = _ := by field_simp
  · intro index probe probeData
    obtain ⟨test, law⟩ := probe_section signed collar atlas index probeData
    have convertLaw (value : collar.sections 0) : pair atlas collar 0 2 value test = _ := law value
    have converges := (tests test).neg
    change Tendsto (fun step => - -(pair atlas collar 0 2 (shifted operator mass (sequence step)) test)) atTop
      (𝓝 (- -(pair atlas collar 0 2 load test))) at converges
    simp only [neg_neg, convertLaw] at converges
    simpa only [← mul_assoc, inv_mul_cancel₀ (scale_ne dim), one_mul] using converges.const_mul (scale dim)⁻¹

theorem isInvertible_of_trivial_kernel (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (action : JacobiAction collar normal force time operator) (kernel : ∀ height, operator height = 0 → height = 0) :
    operator.IsInvertible := by
  obtain ⟨bound, injective⟩ := RoundSignedJacobiMassShift.large_shift_injective signed forceSmooth action
  obtain ⟨mass, large, surjective⟩ := large_shift_surjective signed forceSmooth action bound
  exact RoundSignedJacobiFredholm.isInvertible_of_compact_perturbation kernel
    ((RoundSignedJacobiFredholm.inclusion_compact collar).smul (-mass))
    ⟨ContinuousLinearEquiv.ofBijective (shifted operator mass) (LinearMap.ker_eq_bot.mpr (injective mass large))
      (LinearMap.range_eq_top.mpr surjective), rfl⟩

end Cartan.RoundSignedJacobiShiftedSolve
