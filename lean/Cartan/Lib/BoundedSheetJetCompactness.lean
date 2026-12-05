import Cartan.Lib.ScalarElliptic.Calculus.Compactness.PointwiseCompact
import Mathlib

open Filter Set Metric Topology
open scoped ContDiff NNReal

namespace Cartan.BoundedSheetJetCompactness

variable {Base Value : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
  [FiniteDimensional ℝ Base] [NormedAddCommGroup Value] [NormedSpace ℝ Value]
  [FiniteDimensional ℝ Value]

private theorem compact_models {Target : Type*} [NormedAddCommGroup Target] [ProperSpace Target]
    {domain : Set Base} (opened : IsOpen domain) (maps : ℕ → Base → Target)
    (lip : ℝ≥0) (bound : ℝ) (tail : ∀ᶠ index in atTop, LipschitzOnWith lip (maps index) domain ∧
      ∀ base ∈ domain, ‖maps index base‖ ≤ bound) :
    ∃ model : ℕ → C(domain, Target), IsCompact (closure (range model)) ∧
      ∀ᶠ index in atTop, ∀ base : domain, model index base = maps index base := by
  classical
  let _ := opened.locallyCompactSpace
  let good (index : ℕ) := LipschitzOnWith lip (maps index) domain ∧ ∀ base ∈ domain, ‖maps index base‖ ≤ bound
  let model (index : ℕ) : C(domain, Target) := if valid : good index then
    ⟨domain.domRestrict (maps index), (lipschitzOnWith_iff_restrict.mp valid.1).continuous⟩ else 0
  have modulus (index : ℕ) : LipschitzWith lip (model index) := by
    by_cases valid : good index
    · simp only [model, dite_eq_left valid, ContinuousMap.coe_mk]
      exact lipschitzOnWith_iff_restrict.mp valid.1
    · rw [show model index = 0 by simp [model, valid]]
      exact LipschitzWith.of_dist_le_mul fun _ _ => by simp [mul_nonneg lip.coe_nonneg dist_nonneg]
  refine ⟨model, DifferentialGeometry.Analysis.arzela_ascoli_isCompact_closure_of_pointwise_compact model
    (LipschitzWith.uniformEquicontinuous _ lip modulus).equicontinuous ?_, ?_⟩
  · intro base
    refine ⟨closedBall 0 (max bound 0), isCompact_closedBall _ _, fun index => mem_closedBall_zero_iff.mpr ?_⟩
    by_cases valid : good index
    · simp only [model, dite_eq_left valid, ContinuousMap.coe_mk]
      exact (valid.2 base base.property).trans (le_max_left bound 0)
    · simp [model, valid]
  · filter_upwards [tail] with index valid base
    change good index at valid
    simp [model, valid]

private theorem compact_jet {domain : Set Base} (opened : IsOpen domain) (convex : Convex ℝ domain)
    (maps : ℕ → Base → Value) (smooth : ∀ᶠ index in atTop, ContDiffOn ℝ ∞ (maps index) domain)
    (bounds : ∀ order : ℕ, ∃ bound : ℝ, ∀ᶠ index in atTop,
      ∀ base ∈ domain, ‖iteratedFDeriv ℝ order (maps index) base‖ ≤ bound) (order : ℕ) :
    ∃ model : ℕ → C(domain, Base [×order]→L[ℝ] Value), IsCompact (closure (range model)) ∧
      ∀ᶠ index in atTop, ∀ base : domain, model index base = iteratedFDeriv ℝ order (maps index) base := by
  let _ : FiniteDimensional ℝ (Base [×order]→L[ℝ] Value) :=
    Module.Finite.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨bound, bounded⟩ := bounds order
  obtain ⟨slope, derivativeBound⟩ := bounds (order + 1)
  apply compact_models opened _ slope.toNNReal bound
  filter_upwards [smooth, bounded, derivativeBound] with index regular values derivative
  refine ⟨convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun base inside =>
    (regular.contDiffAt (opened.mem_nhds inside)).differentiableAt_iteratedFDeriv
      (m := order) (by exact_mod_cast ENat.natCast_lt_top order)) ?_, values⟩
  intro base inside
  change ‖fderiv ℝ (iteratedFDeriv ℝ order (maps index)) base‖ ≤ (slope.toNNReal : ℝ)
  rw [norm_fderiv_iteratedFDeriv]
  exact (derivative base inside).trans (Real.le_coe_toNNReal _)

theorem subsequence {Atlas : Type*} [Countable Atlas] {domain : Set Base} (opened : IsOpen domain)
    (convex : Convex ℝ domain) (maps : Atlas → ℕ → Base → Value)
    (smooth : ∀ sheet, ∀ᶠ index in atTop, ContDiffOn ℝ ∞ (maps sheet index) domain)
    (bounds : ∀ sheet (order : ℕ), ∃ bound : ℝ, ∀ᶠ index in atTop,
      ∀ base ∈ domain, ‖iteratedFDeriv ℝ order (maps sheet index) base‖ ≤ bound) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∀ sheet (order : ℕ), ∃ jet : Base → Base [×order]→L[ℝ] Value,
      TendstoLocallyUniformlyOn (fun index => iteratedFDeriv ℝ order (maps sheet (subseq index))) jet atTop domain := by
  classical
  let _ := opened.locallyCompactSpace
  choose model compact agree using fun tag : Atlas × ℕ =>
    compact_jet opened convex (maps tag.1) (smooth tag.1) (bounds tag.1) tag.2
  let bundle (index : ℕ) (tag : Atlas × ℕ) := model tag index
  have inProduct (index : ℕ) : bundle index ∈ {bundle | ∀ tag, bundle tag ∈ closure (range (model tag))} :=
    fun _ => subset_closure ⟨index, rfl⟩
  obtain ⟨limits, _, subseq, increasing, allConv⟩ := (isCompact_pi_infinite compact).tendsto_subseq inProduct
  refine ⟨subseq, increasing, fun sheet order => ?_⟩
  let tag := (sheet, order)
  let jet (base : Base) : Base [×order]→L[ℝ] Value := if inside : base ∈ domain then limits tag ⟨base, inside⟩ else 0
  refine ⟨jet, tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_⟩
  have modelConv : Tendsto (fun index => model tag (subseq index)) atTop (𝓝 (limits tag)) :=
    (tendsto_pi_nhds.mp allConv) tag
  have rawConv := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp modelConv
  apply (rawConv.congr_inseparable ?_).congr_right
  · intro base
    simp [jet, base.property]
  · filter_upwards [increasing.tendsto_atTop.eventually (agree tag)] with index valid base
    exact inseparable_iff_eq.mpr (valid base)

end Cartan.BoundedSheetJetCompactness
