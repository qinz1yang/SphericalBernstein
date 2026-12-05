import Cartan.Lib.RoundHausdorffVariation

noncomputable section

open Set Filter Topology Metric MeasureTheory Cartan.Round
open scoped ContDiff InnerProductSpace

namespace Cartan.AmbientMeanFieldTesting

theorem zero_of_smooth_pairings {dim : ℕ} {carrier : Set (Space dim)} (compact : IsCompact carrier)
    {mass : Measure (Space dim)} (finite : mass carrier < ⊤)
    (positive : ∀ pos ∈ carrier, ∀ region ∈ 𝓝[carrier] pos, 0 < mass region)
    {curvature : Space dim → Space dim} (cont : ContinuousOn curvature carrier)
    (weak : ∀ field : Space dim → Space dim, ContDiff ℝ ∞ field →
      (∫ coord in carrier, ⟪field coord, curvature coord⟫_ℝ ∂mass) = 0) :
    ∀ pos ∈ carrier, curvature pos = 0 := by
  intro pos inside
  by_contra ne
  let vec := curvature pos
  have selfPos : 0 < ⟪vec, curvature pos⟫_ℝ := real_inner_self_pos.mpr ne
  have near : ∀ᶠ coord in 𝓝[carrier] pos, 0 < ⟪vec, curvature coord⟫_ℝ :=
    (continuousWithinAt_const.inner (𝕜 := ℝ) (cont pos inside)).tendsto.eventually_const_lt selfPos
  obtain ⟨radius, radPos, sub⟩ := Metric.mem_nhdsWithin_iff.mp near
  let bump : ContDiffBump pos := ⟨radius / 2, radius, half_pos radPos, half_lt_self radPos⟩
  let field := fun coord => bump coord • vec
  let pairing := fun coord => ⟪field coord, curvature coord⟫_ℝ
  have smooth : ContDiff ℝ ∞ field := bump.contDiff.smul contDiff_const
  have continuousPair : ContinuousOn pairing carrier := smooth.continuous.continuousOn.inner cont
  have measurableCarrier := compact.isClosed.measurableSet
  have integrable : IntegrableOn pairing carrier mass := continuousPair.integrableOn_of_subset_isCompact
    compact measurableCarrier Subset.rfl finite.ne
  have pairEq (coord) : pairing coord = bump coord * ⟪vec, curvature coord⟫_ℝ := real_inner_smul_left _ _ _
  have nonneg : 0 ≤ᵐ[mass.restrict carrier] pairing := by
    filter_upwards [ae_restrict_mem measurableCarrier] with coord hc
    rw [Pi.zero_apply, pairEq]
    by_cases hb : coord ∈ ball pos radius
    · exact mul_nonneg bump.nonneg (sub ⟨hb, hc⟩).le
    · rw [bump.zero_of_le_dist (not_lt.mp hb), zero_mul]
  have atCenter : pairing pos ≠ 0 := by
    rw [pairEq, bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le), one_mul]
    exact selfPos.ne'
  have supportNear : Function.support pairing ∩ carrier ∈ 𝓝[carrier] pos :=
    inter_mem ((continuousPair pos inside).eventually_ne atCenter) self_mem_nhdsWithin
  have integralPos := (setIntegral_pos_iff_support_of_nonneg_ae nonneg integrable).mpr
    (positive pos inside _ supportNear)
  exact integralPos.ne' (weak field smooth)

theorem sphere_setIntegral_inSpace {dim : ℕ} (surface : Set (Cartan.Sphere (dim + 1)))
    (exponent : ℝ) (nonneg : 0 ≤ exponent) (integrand : Space (dim + 2) → ℝ) :
    ∫ coord in inSpace surface, integrand coord ∂μH[exponent] =
      ∫ point in surface, integrand point.val ∂μH[exponent] := by
  let embed : Cartan.Sphere (dim + 1) → Space (dim + 2) := Subtype.val
  have isom : Isometry embed := isometry_subtype_coe
  have preserves : MeasurePreserving embed μH[exponent] ((μH[exponent]).restrict (range embed)) :=
    ⟨isom.continuous.measurable, isom.map_hausdorffMeasure (Or.inl nonneg)⟩
  have measurable : MeasurableEmbedding embed := MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have eqn := preserves.setIntegral_image_emb measurable integrand surface
  rw [Measure.restrict_restrict_of_subset (image_subset_range embed surface)] at eqn
  exact eqn

end Cartan.AmbientMeanFieldTesting
