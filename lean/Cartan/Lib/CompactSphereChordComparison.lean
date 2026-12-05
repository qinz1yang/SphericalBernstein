import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold NNReal

namespace Cartan.CompactSphereChordComparison

variable {domain front back : Type*} [NormedAddCommGroup domain] [NormedSpace ℝ domain]
  [FiniteDimensional ℝ domain] [NormedAddCommGroup front] [NormedSpace ℝ front]
  [NormedAddCommGroup back] [NormedSpace ℝ back]

private theorem local_chords {point : domain} {left : domain → front} {right : domain → back}
    (leftSmooth : ContDiffAt ℝ 1 left point) (rightSmooth : ContDiffAt ℝ 1 right point)
    (rank : Function.Injective (fderiv ℝ right point)) :
    ∃ bound : ℝ, ∃ region ∈ 𝓝 point, ∀ first ∈ region, ∀ second ∈ region,
      dist (left first) (left second) ≤ bound * dist (right first) (right second) := by
  obtain ⟨upper, leftSet, leftMem, leftLip⟩ := (leftSmooth.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨inverse, inversePos, anti⟩ := (fderiv ℝ right point).toLinearMap.injective_iff_antilipschitz.mp rank
  let error := inverse⁻¹ / 2
  have small : error < inverse⁻¹ := by dsimp [error]; exact half_lt_self (inv_pos.mpr inversePos)
  obtain ⟨rightSet, rightMem, approx⟩ := (rightSmooth.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := error) (Or.inr (by dsimp [error]; positivity))
  have anti' := (anti.domRestrict rightSet).add_lipschitzWith approx.lipschitz_sub small
  refine ⟨upper * (((inverse⁻¹ - error)⁻¹ : ℝ≥0) : ℝ), leftSet ∩ rightSet, inter_mem leftMem rightMem, ?_⟩
  intro first hfirst second hsecond
  have reverse := anti'.le_mul_dist ⟨first, hfirst.2⟩ ⟨second, hsecond.2⟩
  simp [Set.domRestrict, add_sub_cancel] at reverse
  calc
    _ ≤ upper * dist first second := leftLip.dist_le_mul first hfirst.1 second hsecond.1
    _ ≤ upper * _ := mul_le_mul_of_nonneg_left reverse upper.coe_nonneg
    _ = _ := (mul_assoc ..).symm

private theorem uniform_chords {space : Type*} [TopologicalSpace space] [CompactSpace space]
    {left : space → front} {right : space → back} (leftCont : Continuous left) (rightCont : Continuous right)
    (injective : Function.Injective right)
    (near : ∀ point, ∃ bound : ℝ, ∃ region ∈ 𝓝 point, ∀ first ∈ region, ∀ second ∈ region,
      dist (left first) (left second) ≤ bound * dist (right first) (right second)) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ first second, dist (left first) (left second) ≤
      bound * dist (right first) (right second) := by
  classical
  let ratio (pair : space × space) := dist (left pair.1) (left pair.2) / dist (right pair.1) (right pair.2)
  have bounded : Bornology.IsBounded (ratio '' univ) := by
    apply Bornology.isBounded_image_of_isLocallyBounded_of_isCompact isCompact_univ
    rintro ⟨first, second⟩
    by_cases same : first = second
    · subst second
      obtain ⟨bound, region, member, compare⟩ := near first
      refine ⟨region ×ˢ region, prod_mem_nhds member member, (isCompact_Icc (a := 0) (b := max 0 bound)).isBounded.subset ?_⟩
      rintro value ⟨⟨arg, other⟩, harg, rfl⟩
      refine ⟨div_nonneg dist_nonneg dist_nonneg, ?_⟩
      by_cases equal : arg = other
      · simp [ratio, equal]
      · exact ((div_le_iff₀ (dist_pos.mpr (injective.ne equal))).mpr (compare _ harg.1 _ harg.2)).trans (le_max_right ..)
    · have cont : ContinuousAt ratio (first, second) :=
        ((leftCont.comp continuous_fst).dist (leftCont.comp continuous_snd)).continuousAt.div
          ((rightCont.comp continuous_fst).dist (rightCont.comp continuous_snd)).continuousAt
          (dist_ne_zero.mpr (injective.ne same))
      exact ⟨ratio ⁻¹' Metric.ball (ratio (first, second)) 1, cont (Metric.ball_mem_nhds _ zero_lt_one),
        Metric.isBounded_ball.subset (image_preimage_subset ..)⟩
  obtain ⟨bound, hbound⟩ := bounded.bddAbove
  refine ⟨max 1 bound, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun first second => ?_⟩
  by_cases same : first = second
  · simp [same]
  · exact (div_le_iff₀ (dist_pos.mpr (injective.ne same))).mp
      ((hbound (mem_image_of_mem ratio (mem_univ (first, second)))).trans (le_max_right ..))

private theorem chart_compare {dim : ℕ} {left : Sphere dim → front} {right : Sphere dim → back}
    (leftSmooth : ContMDiff (𝓡 dim) 𝓘(ℝ, front) 1 left) (rightSmooth : ContMDiff (𝓡 dim) 𝓘(ℝ, back) 1 right)
    (injective : Function.Injective right) (rank : ∀ point, Function.Injective (mfderiv (𝓡 dim) 𝓘(ℝ, back) right point)) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ first second, dist (left first) (left second) ≤
      bound * dist (right first) (right second) := by
  apply uniform_chords leftSmooth.continuous rightSmooth.continuous injective
  intro point
  let chart := chartAt (Vec dim) point
  have memSource : point ∈ chart.source := mem_chart_source _ _
  have memTarget := chart.map_source memSource
  have chartSmooth : ContMDiffAt 𝓘(ℝ, Vec dim) (𝓡 dim) 1 chart.symm (chart point) :=
    (contMDiffOn_chart_symm _ memTarget).contMDiffAt (chart.open_target.mem_nhds memTarget)
  have leftLocal : ContDiffAt ℝ 1 (left ∘ chart.symm) (chart point) :=
    contMDiffAt_iff_contDiffAt.mp (leftSmooth.contMDiffAt.comp _ chartSmooth)
  have rightLocal : ContDiffAt ℝ 1 (right ∘ chart.symm) (chart point) :=
    contMDiffAt_iff_contDiffAt.mp (rightSmooth.contMDiffAt.comp _ chartSmooth)
  have chartRank : Function.Injective (fderiv ℝ (right ∘ chart.symm) (chart point)) := by
    apply RoundVar.injective_of_mfderiv_eq
    rw [mfderiv_comp _ (rightSmooth.contMDiffAt.mdifferentiableAt (by simp)) (chartSmooth.mdifferentiableAt (by simp))]
    exact (rank _).comp ((mdifferentiable_chart (I := 𝓡 dim) point).symm.mfderiv_injective memTarget)
  obtain ⟨bound, region, member, compare⟩ := local_chords leftLocal rightLocal chartRank
  refine ⟨bound, chart.source ∩ chart ⁻¹' region,
    inter_mem (chart.open_source.mem_nhds memSource) ((chart.continuousAt memSource) member), ?_⟩
  intro first hfirst second hsecond
  simpa [chart.left_inv hfirst.1, chart.left_inv hsecond.1] using compare _ hfirst.2 _ hsecond.2

theorem embedding_chords {dim ambient : ℕ} {parametrize : Sphere dim → Sphere ambient}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 ambient) 4 parametrize) :
    ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧ ∀ first second,
      lower * dist first second ≤ dist (parametrize first) (parametrize second) ∧
      dist (parametrize first) (parametrize second) ≤ upper * dist first second := by
  let target := fun point => (parametrize point).val
  have emb := embedding.contMDiff.of_le (show (1 : ℕ∞ω) ≤ 4 by norm_num)
  have smooth : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec (ambient + 1)) 1 target :=
    (contMDiff_coe_sphere (n := ambient) (E := Vec (ambient + 1))).comp emb
  have rank (point : Sphere dim) : Function.Injective (mfderiv (𝓡 dim) 𝓘(ℝ, Vec (ambient + 1)) target point) := by
    change Function.Injective (mfderiv _ _ (Subtype.val ∘ parametrize) point)
    rw [mfderiv_comp _ ((contMDiff_coe_sphere (n := ambient) (m := 1)).contMDiffAt.mdifferentiableAt (by simp))
      (emb.contMDiffAt.mdifferentiableAt (by simp))]
    exact (mfderiv_coe_sphere_injective _).comp (embedding.isImmersion.mfderiv_injective (by norm_num) _)
  have inc := contMDiff_coe_sphere (n := dim) (E := Vec (dim + 1)) (m := 1)
  obtain ⟨upper, upperPos, upperBound⟩ := chart_compare smooth inc Subtype.val_injective
    (mfderiv_coe_sphere_injective (n := dim))
  obtain ⟨inverse, inversePos, inverseBound⟩ := chart_compare inc smooth
    (Subtype.val_injective.comp embedding.isEmbedding.injective) rank
  refine ⟨inverse⁻¹, upper, inv_pos.mpr inversePos, upperPos, fun first second => ⟨?_, upperBound _ _⟩⟩
  rw [inv_mul_le_iff₀ inversePos]
  exact inverseBound _ _

end Cartan.CompactSphereChordComparison
