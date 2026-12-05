import Cartan.Spec.angular_interior_tangent_divergence_integral
import Cartan.Lib.RoundNormalSetup

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal NNReal
open Cartan.Round Cartan.RoundVar Cartan.AngularResidual
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.Proof

private theorem trace_eq_extended_divergence {surface : Set (Cartan.Sphere 6)}
    {field ambient : Space 7 → Space 7} (compact : IsCompact (inSpace surface))
    (regular : Regular 5 (inSpace surface)) (smooth : ContDiff ℝ 1 ambient)
    (agree : EqOn ambient field (inSpace surface)) {point : Cartan.Sphere 6}
    (member : point ∈ surface) : surfaceTrace surface field point =
      tangentialDivergenceT (inSpace surface) ambient point.val := by
  let patch := patchAt 5 (inSpace surface) point.val
  have atPoint : patch.At (inSpace surface) point.val :=
    patchAt_spec regular (mem_image_of_mem _ member)
  obtain ⟨center, domain, baseMem, param⟩ := atPoint
  have localAgree : ∀ᶠ coord in 𝓝 patch.base,
      ambient (patch.chart coord) = (field ∘ patch.chart) coord := by
    filter_upwards [param.1.mem_nhds baseMem] with coord coordMem
    exact agree (chart_mem param coordMem)
  have chain (row : Fin 5) : fderiv ℝ ambient (patch.chart patch.base)
      (first patch.chart patch.base row) = first (field ∘ patch.chart) patch.base row :=
    fderiv_ambient_chart param baseMem (smooth.differentiable (by norm_num) _) localAgree (axis row)
  have formula := tangentialDivergence_chart compact param baseMem (chart_mem param baseMem) ambient
  rw [tangentialDivergence_eq_tangentialDivergenceT] at formula
  change (∑ row, ∑ col, (metric patch.chart patch.base)⁻¹ row col *
    ⟪first (field ∘ patch.chart) patch.base row, first patch.chart patch.base col⟫_ℝ) = _
  rw [← center, formula, Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun row _ => ?_
  have symmetric : (metric patch.chart patch.base)⁻¹ row col = (metric patch.chart patch.base)⁻¹ col row :=
    gramM_inv_symm (chart_inj param baseMem) row col
  rw [symmetric, chain, real_inner_comm]

private theorem trace_zero_outside_support {surface : Set (Cartan.Sphere 6)}
    {field : Space 7 → Space 7} (regular : Regular 5 (inSpace surface))
    {point : Cartan.Sphere 6} (member : point ∈ surface)
    (outside : point.val ∉ closure (Function.support field ∩ inSpace surface)) :
    surfaceTrace surface field point = 0 := by
  let patch := patchAt 5 (inSpace surface) point.val
  have atPoint : patch.At (inSpace surface) point.val :=
    patchAt_spec regular (mem_image_of_mem _ member)
  obtain ⟨center, domain, baseMem, param⟩ := atPoint
  have avoids : (closure (Function.support field ∩ inSpace surface))ᶜ ∈ 𝓝 (patch.chart patch.base) :=
    isClosed_closure.isOpen_compl.mem_nhds (center ▸ outside)
  have germ : (field ∘ patch.chart) =ᶠ[𝓝 patch.base] (0 : Space 5 → Space 7) := by
    filter_upwards [param.1.mem_nhds baseMem, (chart_contDiffAt param baseMem).continuousAt avoids]
      with coord coordMem coordOutside
    change field (patch.chart coord) = 0
    by_contra nonzero
    exact coordOutside (subset_closure ⟨nonzero, chart_mem param coordMem⟩)
  change (∑ row, ∑ col, (metric patch.chart patch.base)⁻¹ row col *
    ⟪first (field ∘ patch.chart) patch.base row, first patch.chart patch.base col⟫_ℝ) = 0
  simp [first, germ.fderiv_eq]

private theorem sphere_integrable_of_normalized_area {surface : Set (Cartan.Sphere 6)}
    {density : Space 7 → ℝ} (finite : IntegrableOn density (inSpace surface) μHE[5]) :
    IntegrableOn (fun point : Cartan.Sphere 6 => density point.val) surface μH[5] := by
  have unscaled : IntegrableOn density (inSpace surface) μH[5] := by
    rw [IntegrableOn, muHE_eq, Measure.restrict_smul] at finite
    exact (integrable_smul_measure (c := (hFactor 5 : ℝ≥0∞)) (by simpa using hFactor_ne_zero 5)
      ENNReal.coe_ne_top).mp finite
  have embedding : MeasurableEmbedding (Subtype.val : Cartan.Sphere 6 → Space 7) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have push : Measure.map (Subtype.val : Cartan.Sphere 6 → Space 7) μH[5] =
      (μH[5] : Measure (Space 7)).restrict (range Subtype.val) :=
    isometry_subtype_coe.map_hausdorffMeasure (Or.inl (by norm_num))
  have transported : IntegrableOn density (Subtype.val '' surface)
      (Measure.map (Subtype.val : Cartan.Sphere 6 → Space 7) μH[5]) := by
    rw [push, IntegrableOn, Measure.restrict_restrict' embedding.measurableSet_range,
      inter_eq_left.2 (image_subset_range _ _)]
    exact unscaled
  have pulled := embedding.integrableOn_map_iff.mp transported
  rwa [preimage_image_eq _ Subtype.val_injective] at pulled

theorem angular_interior_tangent_divergence_integral :
    Cartan.Spec.angular_interior_tangent_divergence_integral := by
  intro surface normal compact reflected field smooth tangent supported
  let carrier := inSpace surface
  have carrierCompact : IsCompact carrier := inSpace_isCompact compact
  have measurableCarrier := carrierCompact.isClosed.measurableSet
  obtain ⟨ambient, ambientSmooth, _, agree⟩ :=
    exists_global_extension carrierCompact reflected.1 (k := 1) le_rfl smooth
  have euclidean := isEuclideanSubmanifold_mono
    (regular_isEuclideanSubmanifold carrierCompact reflected.1) (s := 2) (by norm_num) le_top
  obtain ⟨divIntegrable, _, divIntegral⟩ := submanifold_divergence_identity_compact 5 7 carrier
    univ ambient euclidean ambientSmooth isClosed_univ (by simp) (by simpa using carrierCompact)
  have curvatureZero (point : carrier) :
      ⟪ambient point.val, meanCurvature carrier point.val point.property⟫_ℝ = 0 := by
    obtain ⟨patch, atPoint⟩ := reflected.1 point.val point.property
    obtain ⟨center, domain, baseMem, param⟩ := atPoint
    have chartMember := chart_mem param baseMem
    have unit := reflected.2.1.2 _ _ (chart_patchAt param baseMem)
    have curvature := meanCurvature_chart (S := carrier) (fun _ member => norm_of_mem_inSpace member)
      carrierCompact param baseMem chartMember unit
    rw [meanCurvature_eq_meanCurvatureT, center] at curvature
    rw [meanCurvature_eq_meanCurvatureT, curvature, agree _ point.property, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, (tangent _ point.property).1, (tangent _ point.property).2]
    ring
  let divergence := tangentialDivergenceT carrier ambient
  have divEq (point : carrier) : tangentialDivergence carrier ambient point.val point.property =
      divergence point.val := tangentialDivergence_eq_tangentialDivergenceT point.property ambient
  have finite : IntegrableOn divergence carrier μHE[5] :=
    (integrableOn_iff_comap_subtypeVal measurableCarrier).2
      (divIntegrable.congr (Eventually.of_forall divEq))
  have vanishes : ∫ point in carrier, divergence point ∂μH[5] = 0 := by
    rw [integral_congr_ae (Eventually.of_forall divEq), integral_subtype_comap measurableCarrier divergence,
      integral_congr_ae (Eventually.of_forall curvatureZero), integral_zero, neg_zero,
      setIntegral_muHE_eq] at divIntegral
    exact (mul_eq_zero.mp divIntegral).resolve_left (hFactor_pos 5).ne'
  have traceEq (point : Cartan.Sphere 6) (member : point ∈ surface) :
      surfaceTrace surface field point = divergence point.val :=
    trace_eq_extended_divergence carrierCompact reflected.1 ambientSmooth (fun _ hp => agree _ hp) member
  have surfaceMeas := compact.isClosed.measurableSet
  have fullIntegrable : IntegrableOn (surfaceTrace surface field) surface μH[5] :=
    (sphere_integrable_of_normalized_area finite).congr_fun (fun point member => (traceEq point member).symm) surfaceMeas
  have fullIntegral : ∫ point in surface, surfaceTrace surface field point ∂μH[5] = 0 := by
    rw [setIntegral_congr_fun surfaceMeas traceEq, setIntegral_sphere_eq 6 5 (by norm_num) surface divergence]
    exact vanishes
  have subset : Axial.interior surface ⊆ surface := fun _ member => member.1
  refine ⟨fullIntegrable.mono_set subset, ?_⟩
  change ∫ point in Axial.interior surface, surfaceTrace surface field point ∂μH[5] = 0
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero surfaceMeas subset]
  · exact fullIntegral
  · intro point outside
    exact trace_zero_outside_support reflected.1 outside.1 (fun member => outside.2 (supported point outside.1 member))

end Cartan.Proof
