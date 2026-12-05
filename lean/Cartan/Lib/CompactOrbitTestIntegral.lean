import Mathlib

noncomputable section

open Filter Set MeasureTheory Topology Metric
open scoped ContDiff

namespace Cartan.CompactOrbitTestIntegral

universe u

variable {Index Param : Type*} {Space Target : Type u}
  [TopologicalSpace Index] [CompactSpace Index] [MeasurableSpace Index] [BorelSpace Index]
  [NormedAddCommGroup Space] [NormedSpace ℝ Space] [FiniteDimensional ℝ Space]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]
  [SecondCountableTopology Index] {mass : Measure Index} [IsFiniteMeasure mass]

theorem hasFDerivAt_integral {field : Space → Index → Target}
    {rate : Space → Index → Space →L[ℝ] Target}
    (hc : Continuous field.uncurry) (hr : Continuous rate.uncurry)
    (hd : ∀ point index, HasFDerivAt (field · index) (rate point index) point) (point : Space) :
    HasFDerivAt (fun x => ∫ index, field x index ∂mass) (∫ index, rate point index ∂mass) point := by
  let region := closedBall point 1
  obtain ⟨bound, hbound⟩ := ((isCompact_closedBall point 1).prod (isCompact_univ (X := Index))).bddAbove_image
    hr.norm.continuousOn
  have hs (x : Space) : Continuous (field x) := hc.comp (continuous_const.prodMk continuous_id)
  have hrs : Continuous (rate point) := hr.comp (continuous_const.prodMk continuous_id)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := field) (F' := rate)
    (bound := fun _ => bound) (s := region) (closedBall_mem_nhds _ zero_lt_one)
    (.of_forall fun x => (hs x).aestronglyMeasurable)
    ((hs point).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hrs.aestronglyMeasurable (.of_forall fun index x hx => hbound ⟨(x, index), ⟨hx, mem_univ _⟩, rfl⟩)
    (integrable_const _) (.of_forall fun index x _ => hd x index)

theorem contDiff_integral (order : ℕ) {field : Space × Param → Target}
    (regular : ContDiff ℝ order field) {param : Index → Param} (hp : Continuous param) :
    ContDiff ℝ order (fun x => ∫ index, field (x, param index) ∂mass) := by
  induction order generalizing Target with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    simpa using (continuous_parametric_integral_of_continuous (μ := mass)
      (f := fun x index => field (x, param index))
      (regular.continuous.comp (continuous_fst.prodMk (hp.comp continuous_snd))) isCompact_univ)
  | succ order ih =>
    let incl := ContinuousLinearMap.inl ℝ Space Param
    let partialRate := fun point => (fderiv ℝ field point).comp incl
    have reg : ContDiff ℝ order partialRate := (regular.fderiv_right (m := order) (by simp)).clm_comp contDiff_const
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨_, ih reg, ?_⟩
    intro point
    apply hasFDerivAt_integral (field := fun x index => field (x, param index))
      (rate := fun x index => partialRate (x, param index))
    · exact regular.continuous.comp (continuous_fst.prodMk (hp.comp continuous_snd))
    · exact reg.continuous.comp (continuous_fst.prodMk (hp.comp continuous_snd))
    · intro x index
      exact ((regular.differentiable (by simp) _).hasFDerivAt).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) _ _)

end Cartan.CompactOrbitTestIntegral
