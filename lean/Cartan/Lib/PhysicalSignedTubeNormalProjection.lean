import Cartan.Lib.FoldedMeridianCofactor
import Cartan.Lib.PhysicalCenterCurveTangentCharts
import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.RegularChamberSectionGradient
import Cartan.Lib.SectionTangentCometric
import Cartan.Lib.PhysicalSlabPrincipalOrbitImage
import Cartan.Lib.PhysicalSourceOpenHalvesDense
import Cartan.Lib.PhysicalDistanceZeroParameter
import Cartan.Lib.SlabGaugeTangentGeometry
import Cartan.Lib.TransverseRayFrame

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.PhysicalSignedTubeNormalProjection

open PhysicalSignedTube PhysicalTubeTransfer PhysicalDistanceSchauder PhysicalCenterCurveTangentCharts
open RegularChamberSectionGradient EquatorMeridianStabilizer PhysicalChamberForms PhysicalDistanceHomotopy
open EuclidVar.Analysis.GeometricMeasure.Submanifold

variable {dim : ℕ} {center : PhysicalCenter} {normal : AmbientField dim}

private theorem center_charts_two (tube : SignedTube dim center normal) :
    IsEuclideanSubmanifold (E := Vec (dim + 4)) 2 (centerSet dim center) := by
  refine ⟨by decide, fun point member => ?_⟩
  obtain ⟨domain, region, chart, inside, first, second, regular, rest⟩ := (center_submanifold tube).2 point member
  exact ⟨domain, region, chart, inside, first, second, regular.of_le (by decide), rest⟩

private abbrev projected (center : PhysicalCenter) (normal : AmbientField dim) (point : Vec (dim + 6)) :=
  tangentProjectionT (centerSet dim center) point (normal point)

private theorem projected_rotated (tube : SignedTube dim center normal) (rotation orthogonal)
    {point} (member : point ∈ centerSet dim center) :
    projected center normal (act rotation orthogonal point) = act rotation orthogonal (projected center normal point) := by
  unfold projected
  rw [tube.rotatedNormal _ _ _ member]
  exact SlabGaugeTangentGeometry.projection_map (center_charts_two tube) (Polar.actLinearIsometry rotation orthogonal)
    (fun _ inside => (tube.invariantImage rotation orthogonal).subset (mem_image_of_mem _ inside)) member _

private theorem projected_reflected (tube : SignedTube dim center normal) {point} (member : point ∈ centerSet dim center) :
    projected center normal (reflection dim point) = -reflection dim (projected center normal point) := by
  unfold projected
  rw [tube.reflectedNormal _ member, map_neg]
  exact congrArg Neg.neg (SlabGaugeTangentGeometry.projection_map (center_charts_two tube) (reflection dim).toLinearIsometry
    (by rintro _ ⟨foot, inside, rfl⟩; exact ⟨sigma foot, tube.reflectedImage.subset (mem_image_of_mem _ inside), rfl⟩) member _)

private theorem section_metric_unit [NeZero dim] (tube : SignedTube dim center normal) {site : ℝ × ℝ}
    (inside : site ∈ chamber) : IsUnit (Matrix.gram ℝ (velocity center site)).det := by
  let radial := physicalPoint center site.1 site.2
  let columns := velocity center site
  let area := FoldedMeridianCofactor.areaNormal radial (columns 0) (columns 1)
  have unit : ‖direction area‖ = 1 := (PhysicalSectionRayDifferential.rayFrame_at tube inside).normal_unit
  have nonzero : area ≠ 0 := by
    intro vanish
    simp [vanish, direction] at unit
  have independent : LinearIndependent ℝ (![radial, columns 0, columns 1] : Fin 3 → Vec 4) := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    rw [← FoldedMeridianCofactor.area_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr nonzero)
  apply isUnit_iff_ne_zero.mpr
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have tail := independent.comp Fin.succ (Fin.succ_injective 2)
  convert tail using 1
  funext index
  fin_cases index <;> rfl

private theorem section_projection [NeZero dim] (tube : SignedTube dim center normal) {site : ℝ × ℝ}
    (inside : site ∈ chamber) : projected center normal (inclusion dim (physicalPoint center site.1 site.2)) = 0 := by
  let radial := physicalPoint center site.1 site.2
  let normalVec := compactNormal (physicalPoint center) site.1 site.2
  let point := inclusion dim radial
  let tangent := tangentSpaceT (centerSet dim center) point
  let plane := tangent.comap (inclusion dim).toLinearMap
  have hit : point ∈ centerSet dim center := section_member tube inside
  have normalEq : normal point = inclusion dim normalVec := tube.sectionNormal _ _ inside _ (PhysicalSectionRealization.sectionAxis_unit dim)
  have fixed (pole : Fin 3) : masked pole (projected center normal point) = projected center normal point := by
    rw [← motion_eq_masked, ← projected_rotated tube _ _ hit]
    have unchanged : act (turnMotion pole) (axialMotion dim) point = point := by
      rw [motion_eq_masked]
      change masked pole (inclusion dim radial) = inclusion dim radial
      rw [inclusion_apply, masked_section]
    rw [unchanged]
  let vec := PhysicalSectionRealization.readSection dim (projected center normal point)
  have placed : inclusion dim vec = projected center normal point := fixed_vector fixed
  have member : vec ∈ plane := by
    change inclusion dim vec ∈ tangent
    rw [placed]; exact tangent.starProjection_apply_mem _
  have transverse : normalVec ∉ plane := fun hv => normal_transverse tube hit (normalEq.symm ▸ hv)
  have frame := PhysicalSectionRayDifferential.rayFrame_at tube inside
  have planeEq := SectionTangentCometric.section_plane (plane := plane) (velocity := velocity center site)
    (norm_ne_zero_iff.mp (frame.point_unit.trans_ne one_ne_zero)) frame.perpendicular
    (by intro value hv; rw [← (inclusion dim).inner_map_map]; exact radial_perpendicular hv)
    transverse (fun index => velocity_tangent tube inside index) (section_metric_unit tube inside)
  have ortho : ∀ value ∈ plane, ⟪value, normalVec⟫_ℝ = 0 := by
    rw [planeEq]
    intro value hv
    refine Submodule.span_induction (p := fun value _ => ⟪value, normalVec⟫_ℝ = 0) ?_ (by simp)
      (fun _ _ _ _ hleft hright => by simp [inner_add_left, hleft, hright])
      (fun scalar _ _ hz => by simp [real_inner_smul_left, hz]) hv
    rintro _ ⟨index, rfl⟩
    exact frame.vel_normal index
  have zeroInner := ortho vec member
  rw [← (inclusion dim).inner_map_map, placed, ← normalEq, real_inner_comm] at zeroInner
  have orth := tangent.starProjection_inner_eq_zero (normal point) (projected center normal point) (tangent.starProjection_apply_mem _)
  change ⟪normal point - projected center normal point, projected center normal point⟫_ℝ = 0 at orth
  rw [inner_sub_left, zeroInner, zero_sub, neg_eq_zero] at orth
  exact inner_self_eq_zero.mp orth

set_option maxHeartbeats 1000000 in
theorem projected_normal_zero [NeZero dim] (tube : SignedTube dim center normal) {point} (member : point ∈ centerSet dim center) :
    projected center normal point = 0 := by
  obtain ⟨base, embedded, covers, samples, smooth, _⟩ := tube.parametrization
  let raw := fun source => (base source).val
  have hit (source) : raw source ∈ centerSet dim center := ⟨base source, covers ▸ mem_range_self _, rfl⟩
  have fromSource : Continuous (fun source => projected center normal (raw source)) :=
    (((center_submanifold tube).tangentProjection_continuous).comp
      ((continuous_subtype_val.comp embedded.contMDiff.continuous).subtype_mk hit)).clm_apply smooth.continuous
  let sites := PhysicalSourceChamberHalves.half dim false ∪ PhysicalSourceChamberHalves.half dim true
  have identifies := PhysicalSlabPrincipalOrbitImage.principal_image tube (PhysicalDistanceZeroParameter.signed_zero dim center) covers samples
  have principal : PhysicalGraphChamberProfile.principalSet dim (physicalPoint center) = raw '' sites := by
    have displacedZero : displacedSection dim center 0 = physicalPoint center := by
      funext beta label; simp [displacedSection, sectionHeight, Round.normalPoint]
    simpa [displacedZero, Round.normalPoint, SignedTubeGraphImageMass.displacement, Function.comp_def, raw, sites] using identifies
  have onSites : EqOn (fun source => projected center normal (raw source)) 0 sites := by
    intro source hsource
    change projected center normal (raw source) = 0
    obtain ⟨beta, label, inside, rotation, orthogonal, which⟩ := principal.symm ▸ mem_image_of_mem raw hsource
    let pos := Polar.sectionPoint dim (physicalPoint center beta label)
    have eqPos : inclusion dim (physicalPoint center beta label) = pos := inclusion_apply ..
    have hp : pos ∈ centerSet dim center := eqPos ▸ section_member tube (site := (beta, label)) inside
    have zeroAt : projected center normal pos = 0 := eqPos ▸ section_projection tube (site := (beta, label)) inside
    have moved := projected_rotated tube rotation orthogonal hp
    have hz : projected center normal (act rotation orthogonal pos) = 0 := by
      rw [moved, zeroAt]; exact (Polar.actLinearIsometry rotation orthogonal).map_zero
    rcases which with eqn | eqn
    · rw [show raw source = act rotation orthogonal pos from eqn]; exact hz
    · have hm : act rotation orthogonal pos ∈ centerSet dim center := (tube.invariantImage rotation orthogonal).subset (mem_image_of_mem _ hp)
      rw [show raw source = reflection dim (act rotation orthogonal pos) from eqn, projected_reflected tube hm, hz, map_zero, neg_zero]
  obtain ⟨target, htarget, rfl⟩ := member
  obtain ⟨source, rfl⟩ := covers.symm ▸ htarget
  exact onSites.closure fromSource continuous_const (PhysicalSourceOpenHalvesDense.dense_halves (NeZero.pos dim) source)

theorem normal_embedding [NeZero dim] (tube : SignedTube dim center normal) {base : Parametrization dim}
    (embedded : IsSmoothEmbedding (𝓡 (dim + 4)) (𝓡 (dim + 5)) 4 base) (covers : range base = surface dim center)
    (smooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 3 (TransverseRayFrame.field base normal)) :
    NormalEmbedding 4 3 base normal := by
  have hit (source) : (base source).val ∈ centerSet dim center := ⟨_, covers ▸ mem_range_self source, rfl⟩
  refine ⟨embedded, smooth, covers.symm ▸ tube.unit, ?_⟩
  intro foot velocity
  obtain ⟨curve, origin, regular, rate⟩ := TransverseRayFrame.realize (src := 𝓡 (dim + 4)) foot velocity
  subst foot
  have posSmooth : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) 4 (TransverseRayFrame.position base) :=
    contMDiff_coe_sphere.comp embedded.contMDiff
  have derivative := TransverseRayFrame.curve_derivative regular (posSmooth.mdifferentiableAt (by decide))
  rw [rate] at derivative
  have tangent := SlabGaugeTangentGeometry.curve_velocity (center_charts_two tube) derivative (Eventually.of_forall fun time => hit (curve time))
  have orth := (tangentSpaceT (centerSet dim center) (base (curve 0)).val).starProjection_inner_eq_zero
    (normal (base (curve 0)).val) _ tangent
  change ⟪normal (base (curve 0)).val - projected center normal (base (curve 0)).val, _⟫_ℝ = 0 at orth
  rwa [projected_normal_zero tube (hit _), sub_zero] at orth

end Cartan.PhysicalSignedTubeNormalProjection
