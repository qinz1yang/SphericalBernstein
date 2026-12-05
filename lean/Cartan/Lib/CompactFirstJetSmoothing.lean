import Mathlib

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Cartan.CompactFirstJetSmoothing

abbrev Space (dim : ℕ) := EuclideanSpace ℝ (Fin dim)

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]

theorem smooth_approximation {field : Space dim → Target} (regular : ContDiff ℝ 1 field)
    (compact : HasCompactSupport field) (epsilon : ℝ) (positive : 0 < epsilon) :
    ∃ approx : Space dim → Target, ContDiff ℝ ∞ approx ∧
      ∀ point, dist (approx point) (field point) < epsilon ∧
        dist (fderiv ℝ approx point) (fderiv ℝ field point) < epsilon := by
  have half := half_pos positive
  obtain ⟨rad₁, pos₁, near₁⟩ := Metric.uniformContinuous_iff.mp
    (compact.uniformContinuous_of_continuous regular.continuous) (epsilon / 2) half
  have derivCont := regular.continuous_fderiv one_ne_zero
  obtain ⟨rad₂, pos₂, near₂⟩ := Metric.uniformContinuous_iff.mp
    ((compact.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous derivCont) (epsilon / 2) half
  let radius := min rad₁ rad₂
  have radPos : 0 < radius := lt_min pos₁ pos₂
  let bump : ContDiffBump (0 : Space dim) := ⟨radius / 2, radius, half_pos radPos, half_lt_self radPos⟩
  let kernel := bump.normed volume
  let approx := kernel ⋆[lsmul ℝ ℝ, volume] field
  have smooth : ContDiff ℝ ∞ approx := bump.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    bump.contDiff_normed regular.continuous.locallyIntegrable
  refine ⟨approx, smooth, fun point => ⟨?_, ?_⟩⟩
  · apply lt_of_le_of_lt (bump.dist_normed_convolution_le regular.continuous.aestronglyMeasurable
      (fun loc member => (near₁ ((mem_ball.mp member).trans_le (min_le_left _ _))).le)) (half_lt_self positive)
  · have derivative := compact.hasFDerivAt_convolution_right (L := lsmul ℝ ℝ)
      ((bump.continuous_normed (μ := volume)).locallyIntegrable (μ := volume)) regular point
    change dist (fderiv ℝ (kernel ⋆[lsmul ℝ ℝ, volume] field) point) _ < _
    rw [derivative.fderiv]
    change dist ((kernel ⋆[lsmul ℝ ℝ, volume] (fderiv ℝ field)) point) _ < _
    exact lt_of_le_of_lt (bump.dist_normed_convolution_le derivCont.aestronglyMeasurable
      (fun loc member => (near₂ ((mem_ball.mp member).trans_le (min_le_right _ _))).le)) (half_lt_self positive)

theorem neighborhood_of_firstJet {Base : Type*} [TopologicalSpace Base] [CompactSpace Base]
    {field : Space dim → Target} (regular : ContDiff ℝ 1 field) (compact : HasCompactSupport field)
    {position : Base → Space dim} (continuous : Continuous position)
    {condition : Base → Target → (Space dim →L[ℝ] Target) → Prop}
    (stable : ∀ base, ∀ᶠ arg : Base × Target × (Space dim →L[ℝ] Target) in
      𝓝 (base, field (position base), fderiv ℝ field (position base)), condition arg.1 arg.2.1 arg.2.2) :
    ∃ approx : Space dim → Target, ContDiff ℝ ∞ approx ∧
      ∀ base, condition base (approx (position base)) (fderiv ℝ approx (position base)) := by
  have localMargin (base : Base) : ∀ᶠ arg : ℝ × Base in 𝓝 (0, base), ∀ value linear,
      dist value (field (position arg.2)) < arg.1 → dist linear (fderiv ℝ field (position arg.2)) < arg.1 →
      condition arg.2 value linear := by
    have neighborhood := stable base
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at neighborhood
    obtain ⟨baseSet, baseNear, jetSet, jetNear, fits⟩ := neighborhood
    obtain ⟨radius, positive, within⟩ := Metric.mem_nhds_iff.mp jetNear
    have first := (regular.continuous.comp continuous).continuousAt (x := base)
    have second := ((regular.continuous_fderiv one_ne_zero).comp continuous).continuousAt (x := base)
    have radial : Iio (radius / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (half_pos positive)
    filter_upwards [continuousAt_fst.preimage_mem_nhds radial, continuousAt_snd.preimage_mem_nhds baseNear,
        continuousAt_snd.preimage_mem_nhds ((first.prodMk second).preimage_mem_nhds (ball_mem_nhds _ (half_pos positive)))]
      with arg short member jetClose value linear valueClose linearClose
    apply fits member (y := (value, linear)) (within ?_)
    apply lt_of_le_of_lt (dist_triangle (value, linear) (field (position arg.2), fderiv ℝ field (position arg.2)) _)
    have near : dist (value, linear) (field (position arg.2), fderiv ℝ field (position arg.2)) < arg.1 :=
      max_lt valueClose linearClose
    change arg.1 < radius / 2 at short
    exact (add_lt_add (near.trans short) (mem_ball.mp jetClose)).trans_eq (add_halves radius)
  have uniform := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun radius base => ∀ value linear, dist value (field (position base)) < radius →
      dist linear (fderiv ℝ field (position base)) < radius → condition base value linear) (fun base _ => localMargin base)
  have positivityAt : ∀ᶠ epsilon : ℝ in 𝓝[>] 0, 0 < epsilon := self_mem_nhdsWithin
  obtain ⟨epsilon, epsilonPos, allFit⟩ := (positivityAt.and (uniform.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨approx, smooth, close⟩ := smooth_approximation regular compact epsilon epsilonPos
  exact ⟨approx, smooth, fun base => allFit base (mem_univ _) _ _ (close _).1 (close _).2⟩

end Cartan.CompactFirstJetSmoothing
