import Cartan.Lib.SchauderShortGraphPatchGeometry
import Cartan.Lib.EuclidVarDivergence
import Cartan.Lib.PatchHausdorffGramDensity

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace Cartan.SchauderAtlasIntrinsicGeometry

open PhysicalSchauderAtlas EuclidVar.Analysis.GeometricMeasure.Submanifold
open SchauderShortGraphPatchGeometry (chart_mem chart_inj)

variable {dim amb : ℕ} {carrier : Set (Vec amb)}

theorem radius_one_cover (atlas : Atlas dim amb carrier) :
    carrier = ⋃ index, (atlas.patch index).chart '' ball dim 1 := by
  ext point
  constructor
  · intro member
    obtain ⟨index, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [atlas.partition point member]; exact one_ne_zero)
    let patch := atlas.patch index
    have supported : point ∈ tsupport patch.cutoff := subset_tsupport _ nonzero
    exact mem_iUnion_of_mem index ⟨_, patch.cutoffInside point supported, patch.recovers point member supported⟩
  · intro member
    obtain ⟨index, coord, inside, rfl⟩ := mem_iUnion.mp member
    exact chart_mem _ (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) inside)

theorem compact_carrier (atlas : Atlas dim amb carrier) : IsCompact carrier := by
  let disk := Metric.closedBall (0 : Vec dim) 1
  have sub : disk ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  have eqn : carrier = ⋃ index, (atlas.patch index).chart '' disk := by
    apply Subset.antisymm
    · exact (radius_one_cover atlas).subset.trans (iUnion_mono fun _ => image_mono Metric.ball_subset_closedBall)
    · refine iUnion_subset fun index => ?_
      rintro _ ⟨coord, hc, rfl⟩
      exact chart_mem _ (sub hc)
  rw [eqn]
  exact isCompact_iUnion fun index => (isCompact_closedBall _ _).image_of_continuousOn
    ((atlas.patch index).regular.continuousOn.mono sub)

theorem chart_left_differential (patch : Patch dim amb carrier) {coord : Vec dim}
    (inside : coord ∈ ball dim 3) :
    LeftInverse patch.project (fderiv ℝ patch.chart coord) := by
  have chartDiff := (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inside)).differentiableAt
    (by decide)
  have deriv := patch.project.hasFDerivAt.comp coord
    (chartDiff.hasFDerivAt.sub_const patch.origin)
  have agree : (fun site => patch.project (patch.chart site - patch.origin)) =ᶠ[𝓝 coord] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds inside] with site hs using patch.leftInverse site hs
  have derivId := deriv.congr_of_eventuallyEq agree.symm
  have eqn := derivId.unique (hasFDerivAt_id coord)
  exact fun vector => DFunLike.congr_fun eqn vector

theorem local_parametrization (patch : Patch dim amb carrier) (closed : IsClosed carrier) :
    ∃ region, IsLocalParametrization 4 carrier (ball dim 3) region patch.chart := by
  obtain ⟨region, isOpenRegion, eqn⟩ := patch.image
  refine ⟨region, Metric.isOpen_ball, isOpenRegion, patch.regular, chart_inj patch,
    eqn.trans (inter_comm ..), ?_, fun _ inside => (chart_left_differential patch inside).injective⟩
  intro compactSet compact withinRegion
  let reader := fun point => patch.project (point - patch.origin)
  have same : ball dim 3 ∩ patch.chart ⁻¹' compactSet = reader '' (compactSet ∩ carrier) := by
    ext coord
    constructor
    · rintro ⟨inside, member⟩
      exact ⟨_, ⟨member, chart_mem patch inside⟩, patch.leftInverse coord inside⟩
    · rintro ⟨point, ⟨member, onCarrier⟩, rfl⟩
      obtain ⟨base, inside, rfl⟩ := eqn.symm ▸ (show point ∈ carrier ∩ region from
        ⟨onCarrier, withinRegion member⟩)
      rw [show reader (patch.chart base) = base from patch.leftInverse base inside]
      exact ⟨inside, member⟩
  rw [same]
  exact (compact.inter_right closed).image (patch.project.continuous.comp (continuous_id.sub continuous_const))

theorem atlas_submanifold (atlas : Atlas dim amb carrier) :
    IsEuclideanSubmanifold (E := Vec dim) 4 carrier := by
  refine ⟨by decide, fun point member => ?_⟩
  obtain ⟨index, coord, inside, rfl⟩ := mem_iUnion.mp ((radius_one_cover atlas) ▸ member)
  obtain ⟨region, localChart⟩ := local_parametrization (atlas.patch index) (compact_carrier atlas).isClosed
  have atThree : coord ∈ ball dim 3 := Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) inside
  exact ⟨_, region, _, (localChart.image_eq ▸ mem_image_of_mem _ atThree).1, localChart⟩

theorem chart_tangent_range (patch : Patch dim amb carrier) (closed : IsClosed carrier)
    {coord : Vec dim} (inside : coord ∈ ball dim 3) :
    tangentSpaceT carrier (patch.chart coord) = (fderiv ℝ patch.chart coord).toLinearMap.range := by
  obtain ⟨region, localChart⟩ := local_parametrization patch closed
  exact tangent_basics.1 dim amb 4 carrier _ region _ (by decide) localChart coord inside

theorem hausdorff_finite_carrier (atlas : Atlas dim amb carrier) : μH[(dim : ℝ)] carrier < ⊤ := by
  let disk := Metric.closedBall (0 : Vec dim) 2
  have sub : disk ⊆ ball dim 3 := Metric.closedBall_subset_ball (by norm_num)
  have finiteDisk : μH[(dim : ℝ)] disk < ⊤ := by
    rw [show (μH[(dim : ℝ)] : Measure (Vec dim)) = PatchHausdorffArea.normalization dim • volume
      from Measure.isAddLeftInvariant_eq_smul _ _]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (isCompact_closedBall _ _).measure_lt_top
  have finitePiece (index : Fin atlas.count) : μH[(dim : ℝ)] ((atlas.patch index).chart '' ball dim 1) < ⊤ := by
    have incl : ball dim 1 ⊆ disk := (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)).trans
      Metric.ball_subset_closedBall
    obtain ⟨bound, lip⟩ := ((atlas.patch index).regular.mono sub).exists_lipschitzOnWith (by decide)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    exact ((measure_mono (image_mono incl)).trans (lip.hausdorffMeasure_image_le (by positivity))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) finiteDisk)
  rw [radius_one_cover atlas]
  exact (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun index _ => finitePiece index)

end Cartan.SchauderAtlasIntrinsicGeometry
