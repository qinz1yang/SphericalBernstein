import Cartan.Lib.PhysicalChordGauge
import Cartan.Lib.RoundExtension

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.SlabGaugeTangentGeometry

open EuclidVar.Analysis.GeometricMeasure.Submanifold

variable {dim amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb}

theorem tangent_finrank (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    (member : point ∈ surface) : Module.finrank ℝ (tangentSpaceT surface point) = dim := by
  obtain ⟨domain, region, chart, inside, localChart⟩ := charts.2 point member
  obtain ⟨base, hbase, rfl⟩ := localChart.image_eq.symm.subset ⟨inside, member⟩
  rw [tangentSpace_of_mem member, localChart.tangentSpace_eq_range_fderiv charts.1 hbase,
    LinearMap.finrank_range_of_inj (localChart.injective_fderiv hbase)]
  exact finrank_euclideanSpace_fin

theorem curve_velocity (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    {curve : ℝ → Vec amb} {speed : Vec amb} (velocity : HasDerivAt curve speed 0)
    (inside : ∀ᶠ time in 𝓝 0, curve time ∈ surface) : speed ∈ tangentSpaceT surface (curve 0) := by
  have member := inside.self_of_nhds
  obtain ⟨domain, region, chart, hregion, localChart⟩ := charts.2 (curve 0) member
  obtain ⟨base, hbase, same⟩ := localChart.image_eq.symm.subset ⟨hregion, member⟩
  have smooth : ContDiffAt ℝ 2 chart base := localChart.contDiffOn.contDiffAt (localChart.isOpen_source.mem_nhds hbase)
  obtain ⟨reader, reg, atBase, left⟩ := RoundVar.exists_local_leftInverse_contDiff (k := 2) smooth (by decide)
    (localChart.injective_fderiv hbase)
  have inChart : Tendsto curve (𝓝 0) (𝓝[region ∩ surface] (curve 0)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨velocity.continuousAt.tendsto,
      (velocity.continuousAt.tendsto.eventually (localChart.isOpen_target.mem_nhds hregion)).and inside⟩
  have invTends := (localChart.invFunOn_continuousOn (curve 0) ⟨hregion, member⟩).tendsto.comp inChart
  rw [← same, localChart.injOn.leftInvOn_invFunOn hbase] at invTends
  have agrees : curve =ᶠ[𝓝 0] chart ∘ reader ∘ curve := by
    filter_upwards [invTends.eventually left, inChart.eventually self_mem_nhdsWithin] with time hleft hin
    have heq := invFunOn_eq (localChart.image_eq.symm.subset hin)
    change curve time = chart (reader (curve time))
    simp only [Function.comp_apply] at hleft
    rw [heq] at hleft
    rw [hleft, heq]
  have first := ((reg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 velocity same)
  have second := (smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 first
    (show base = reader (curve 0) by rw [← same, atBase])
  have unique := velocity.unique (second.congr_of_eventuallyEq agrees)
  rw [← same, tangentSpace_of_mem (same ▸ member : chart base ∈ surface),
    localChart.tangentSpace_eq_range_fderiv charts.1 hbase, unique]
  exact LinearMap.mem_range_self _ _

theorem map_tangent_le (motion : Vec amb →ₗᵢ[ℝ] Vec amb) (preserves : MapsTo motion surface surface) :
    (tangentSpaceT surface point).map motion.toLinearMap ≤ tangentSpaceT surface (motion point) := by
  rw [Submodule.map_le_iff_le_comap, tangentSpaceT, Submodule.span_le]
  rintro speed ⟨curve, smooth, maps, start, deriv⟩
  apply Submodule.subset_span
  exact ⟨motion ∘ curve, motion.toContinuousLinearMap.contDiff.comp_contDiffOn smooth,
    preserves.comp maps, congrArg motion start, motion.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 deriv⟩

theorem projection_map (charts : IsEuclideanSubmanifold (E := Vec dim) 2 surface)
    (motion : Vec amb →ₗᵢ[ℝ] Vec amb) (preserves : MapsTo motion surface surface)
    (member : point ∈ surface) (vector : Vec amb) :
    tangentProjectionT surface (motion point) (motion vector) = motion (tangentProjectionT surface point vector) := by
  let source := tangentSpaceT surface point
  let target := tangentSpaceT surface (motion point)
  have same : source.map motion.toLinearMap = target := by
    apply Submodule.eq_of_le_of_finrank_le (map_tangent_le motion preserves)
    rw [← (source.equivMapOfInjective motion.toLinearMap motion.injective).finrank_eq]
    exact (tangent_finrank charts (preserves member)).le.trans (tangent_finrank charts member).ge
  apply target.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← same]
    exact ⟨_, source.starProjection_apply_mem vector, rfl⟩
  · intro test htest
    rw [← same] at htest
    obtain ⟨original, horiginal, rfl⟩ := htest
    change ⟪motion vector - motion (source.starProjection vector), motion original⟫_ℝ = 0
    rw [← map_sub, LinearIsometry.inner_map_map]
    exact source.starProjection_inner_eq_zero _ _ horiginal

end Cartan.SlabGaugeTangentGeometry
