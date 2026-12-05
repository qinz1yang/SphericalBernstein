import Cartan.Lib.PhysicalCenterHausdorffEnergy
import Cartan.Lib.SchauderShortGraphMass
import Cartan.Lib.SchauderChartRayImmersion

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalCenterCurveTangentCharts

open PhysicalSchauderAtlas PhysicalDistanceSchauder PhysicalSignedTube
open EuclidVar.Analysis.GeometricMeasure.Submanifold

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem patch_rank_zero (tube : SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) {coord} (inside : coord ∈ ball (dim + 4) 3) :
    Injective (fun pair : Vec (dim + 4) × ℝ =>
      fderiv ℝ patch.chart coord pair.1 + pair.2 • normal (patch.chart coord)) := by
  have rank := (SchauderChartRayImmersion.patch_data_at tube patch inside).2 0 (by norm_num)
  simpa [PhysicalSchauderLinearJets.rankAt, Round.normalPoint, Round.normalDirection] using rank

theorem patch_parametrization (tube : SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) :
    ∃ region, IsLocalParametrization 4 (centerSet dim center) (ball (dim + 4) 3) region patch.chart := by
  obtain ⟨region, opened, imageEq⟩ := patch.image
  refine ⟨region, Metric.isOpen_ball, opened, patch.regular, SchauderShortGraphPatchGeometry.chart_inj patch,
    imageEq.trans (inter_comm ..), ?_, ?_⟩
  · intro compactSet compact contained
    let project := fun pos => patch.project (pos - patch.origin)
    have equal : ball (dim + 4) 3 ∩ patch.chart ⁻¹' compactSet =
        project '' (compactSet ∩ centerSet dim center) := by
      ext coord
      constructor
      · rintro ⟨hcoord, hcompact⟩
        exact ⟨patch.chart coord, ⟨hcompact, SchauderShortGraphPatchGeometry.chart_mem patch hcoord⟩,
          patch.leftInverse coord hcoord⟩
      · rintro ⟨pos, ⟨hcompact, hpos⟩, rfl⟩
        obtain ⟨coord, hin, rfl⟩ := imageEq.symm ▸ (show pos ∈ centerSet dim center ∩ region from ⟨hpos, contained hcompact⟩)
        change patch.project (patch.chart coord - patch.origin) ∈ _
        rw [patch.leftInverse coord hin]
        exact ⟨hin, hcompact⟩
    rw [equal]
    exact (compact.inter_right (SchauderShortGraphMass.center_compact tube).isClosed).image
      (patch.project.continuous.comp (continuous_id.sub continuous_const))
  · intro coord hcoord first second equal
    exact congrArg Prod.fst (patch_rank_zero tube patch hcoord (a₁ := (first, 0)) (a₂ := (second, 0))
      (by simpa using equal))

theorem patch_cover {size amb : ℕ} {carrier : Set (Vec amb)} (atlas : Atlas size amb carrier)
    {point} (member : point ∈ carrier) : ∃ index coord, coord ∈ ball size 3 ∧ (atlas.patch index).chart coord = point := by
  obtain ⟨index, active⟩ : ∃ index, (atlas.patch index).cutoff point ≠ 0 := by
    by_contra! allZero
    have eqn := atlas.partition point member
    simp [allZero] at eqn
  have inside := subset_tsupport _ active
  exact ⟨index, _, Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) ((atlas.patch index).cutoffInside point inside),
    (atlas.patch index).recovers point member inside⟩

theorem center_submanifold (tube : SignedTube dim center normal) :
    IsEuclideanSubmanifold (E := Vec (dim + 4)) 4 (centerSet dim center) := by
  obtain ⟨atlas⟩ := Proof.physical_schauder_finite_graph_atlas dim center normal tube
  refine ⟨by decide, fun point member => ?_⟩
  obtain ⟨index, coord, hcoord, rfl⟩ := patch_cover atlas member
  obtain ⟨region, chart⟩ := patch_parametrization tube (atlas.patch index)
  exact ⟨_, region, _, (chart.image_eq ▸ mem_image_of_mem _ hcoord : _ ∈ region ∩ centerSet dim center).1, chart⟩

theorem normal_transverse (tube : SignedTube dim center normal) {point} (member : point ∈ centerSet dim center) :
    normal point ∉ tangentSpaceT (centerSet dim center) point := by
  obtain ⟨atlas⟩ := Proof.physical_schauder_finite_graph_atlas dim center normal tube
  obtain ⟨index, coord, hcoord, rfl⟩ := patch_cover atlas member
  obtain ⟨region, chart⟩ := patch_parametrization tube (atlas.patch index)
  rw [tangentSpace_of_mem member, chart.tangentSpace_eq_range_fderiv (by decide) hcoord member]
  rintro ⟨direction, equal⟩
  have same := patch_rank_zero tube (atlas.patch index) hcoord (a₁ := (direction, 0)) (a₂ := (0, 1))
    (by simpa using equal)
  exact zero_ne_one (congrArg Prod.snd same)

theorem radial_perpendicular {point vector} (member : vector ∈ tangentSpaceT (centerSet dim center) point) :
    ⟪vector, point⟫_ℝ = 0 := by
  change vector ∈ Submodule.span ℝ _ at member
  refine Submodule.span_induction (p := fun vec _ => ⟪vec, point⟫_ℝ = 0) ?_ (by simp)
    (fun _ _ _ _ first second => by simp [inner_add_left, first, second])
    (fun scalar _ _ equal => by simp [real_inner_smul_left, equal]) member
  rintro vel ⟨curve, _, maps, origin, derivative⟩
  have equal : (fun time => ⟪curve time, curve time⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with time inside
    obtain ⟨pos, _, eqn⟩ := maps inside
    rw [← eqn, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere pos, one_pow]
  have zero := ((derivative.inner ℝ derivative).congr_of_eventuallyEq equal.symm).unique (hasDerivAt_const (0 : ℝ) 1)
  rw [origin, real_inner_comm point vel] at zero
  linarith [real_inner_comm vel point]

theorem density_continuous (tube : SignedTube dim center normal) (test : PhysicalHessianEnergyCore.Test dim center) :
    ContinuousOn (PhysicalCenterHausdorffEnergy.testDensity test) (centerSet dim center) := by
  have reg : PhysicalDistanceHomotopy.SignedC2 dim center test.val := test.property
  have grad : Continuous (gradient test.val) :=
    (InnerProductSpace.toDual ℝ (Vec (dim + 6))).symm.continuous.comp (reg.regular.continuous_fderiv (by decide))
  have projected : ContinuousOn (tangentProjectionT (centerSet dim center)) (centerSet dim center) :=
    continuousOn_iff_continuous_domRestrict.mpr (center_submanifold tube).tangentProjection_continuous
  exact (reg.regular.continuous.continuousOn.pow 2).add ((projected.clm_apply grad.continuousOn).norm.pow 2)

end Cartan.PhysicalCenterCurveTangentCharts
