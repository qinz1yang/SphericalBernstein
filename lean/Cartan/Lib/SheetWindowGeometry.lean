import Cartan.Lib.FoldedGateSheetLimits
import Cartan.Lib.NormalTubeCoords
import Cartan.Lib.RoundSphereNormalCover
import Cartan.Lib.SheetWindowRetraction
import Cartan.Lib.RoundExtension

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace Cartan.SheetWindowGeometry

open FoldedGateImages FoldedGateSheetLimits Round NormalTube

theorem sphereImage_tube {dim : ℕ} {limit : Surface dim}
    (sphere : FoldedCenterPreparation.SphereImage dim (limit : Set _)) :
    ∃ normal : Vec (dim + 6) → Vec (dim + 6), UnitNormal (dim + 4) (inSpace (limit : Set _)) normal ∧
      ∃ radius, TubeData (limit : Set _) normal radius := by
  obtain ⟨embedding, smooth, image⟩ := sphere
  let : SimplyConnectedSpace (Sphere (dim + 4)) := RoundTopology.simplyConnectedSpace_sphere_of_two_le (by omega)
  obtain ⟨normal, _, unit⟩ := RoundSphereNormalCover.sphere_embedding_normal
    (dim := dim + 4) (by omega) embedding smooth
  have closed := RoundVar.closedSurface_of_embedding (dim + 4) (Sphere (dim + 4)) embedding smooth
  rw [image] at unit closed
  exact ⟨normal, unit, exists_tubeData closed unit⟩

theorem tube_ambient_readers {dim : ℕ} {surface : Set (Sphere (dim + 1))}
    {normal : Vec (dim + 2) → Vec (dim + 2)} {radius : ℝ} (tube : TubeData surface normal radius)
    {center : Sphere (dim + 1)} (member : center ∈ surface) :
    ∃ (region : Set (Vec (dim + 2))) (foot : Vec (dim + 2) → Vec (dim + 2))
        (height : Vec (dim + 2) → ℝ), IsOpen region ∧ center.val ∈ region ∧
      ContDiffOn ℝ ∞ foot region ∧ ContDiffOn ℝ ∞ height region ∧
      (∀ query : Sphere (dim + 1), query.val ∈ region → query ∈ tubeRegion surface normal radius ∧
        foot query.val = TubeData.foot surface normal radius query ∧
        height query.val = TubeData.height surface normal radius query) := by
  have atCenter : center ∈ tubeRegion surface normal radius :=
    ⟨center.val, ⟨center, member, rfl⟩, 0, by simp [tube.pos], by simp [normalPoint]⟩
  obtain ⟨chart, region, regionOpen, inside, smooth, good, represents⟩ :=
    tube.local_rep tube.pos le_rfl atCenter
  refine ⟨region, fun query => chart.X (chart.G query).1, fun query => (chart.G query).2.1,
    regionOpen, inside, ?_, ?_, ?_⟩
  · intro query hq
    exact ((chart.chart.contDiffAt_X (chart.ball_sub (good query hq))).comp query
      (contDiffAt_fst.comp query (smooth.contDiffAt (regionOpen.mem_nhds hq)))).contDiffWithinAt
  · exact contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn smooth)
  · intro query hq
    obtain ⟨mem, foot, height⟩ := represents query hq
    exact ⟨mem, foot.symm, height.symm⟩

theorem global_tube_readers {dim : ℕ} {surface : Set (Sphere (dim + 1))}
    {normal : Vec (dim + 2) → Vec (dim + 2)} {radius : ℝ} (tube : TubeData surface normal radius) :
    ∃ (region : Set (Vec (dim + 2))) (foot : Vec (dim + 2) → Vec (dim + 2)) (height : Vec (dim + 2) → ℝ),
      IsOpen region ∧ inSpace surface ⊆ region ∧ ContDiff ℝ ∞ foot ∧ ContDiff ℝ ∞ height ∧
      (∀ base ∈ inSpace surface, foot base = base ∧ height base = 0) ∧
      ∀ query : Sphere (dim + 1), query.val ∈ region → foot query.val ∈ inSpace surface ∧
        query.val = normalPoint (foot query.val) (normal (foot query.val)) (height query.val) := by
  classical
  let canonical := fun query : Sphere (dim + 1) =>
    (TubeData.foot surface normal radius query, TubeData.height surface normal radius query)
  let property := fun patch : Set (Vec (dim + 2)) => IsOpen patch ∧
    ∃ field : Vec (dim + 2) → Vec (dim + 2) × ℝ, ContDiffOn ℝ ∞ field patch ∧
      ∀ query : Sphere (dim+1), query.val ∈ patch → query ∈ tubeRegion surface normal radius ∧
        field query.val = canonical query
  have covers : ∀ point ∈ inSpace surface, ∃ patch, IsOpen patch ∧ point ∈ patch ∧ property patch := by
    rintro _ ⟨query, mem, rfl⟩
    obtain ⟨patch, foot, angle, opened, inside, sf, sa, reads⟩ := tube_ambient_readers tube mem
    refine ⟨patch, opened, inside, opened, fun base => (foot base, angle base), sf.prodMk sa, ?_⟩
    intro base hb
    obtain ⟨enters, hf, ha⟩ := reads base hb
    exact ⟨enters, Prod.ext hf ha⟩
  obtain ⟨count, weight, region, opened, includes, sums, good⟩ :=
    RoundVar.exists_finite_smooth_partition_near_compact _ property tube.compact covers
  choose patches hp supports using fun label => (good label).2.2
  choose fields smooth agrees using fun label => (hp label).2
  let total := fun point => ∑ label, weight label point • fields label point
  have regular : ContDiff ℝ ∞ total := by
    apply ContDiff.sum
    intro label _
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hit : point ∈ tsupport (weight label)
    · exact (good label).1.contDiffAt.smul ((smooth label).contDiffAt ((hp label).1.mem_nhds (supports label hit)))
    · apply (contDiffAt_const (c := (0 : Vec (dim + 2) × ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hit] with query hq
      simp [hq]
  have reads (query : Sphere (dim+1)) (member : query.val ∈ region) :
      query ∈ tubeRegion surface normal radius ∧ total query.val = canonical query := by
    have sum := sums query.val member
    have anyWeight : ∃ label, weight label query.val ≠ 0 := by
      by_contra! allZero
      simp [allZero] at sum
    obtain ⟨one, active⟩ := anyWeight
    refine ⟨(agrees one query (supports one (subset_closure active))).1, ?_⟩
    calc total query.val = ∑ label, weight label query.val • canonical query := by
          apply Finset.sum_congr rfl
          intro label _
          by_cases onPatch : weight label query.val = 0
          · simp [onPatch]
          · rw [(agrees label query (supports label (subset_closure onPatch))).2]
      _ = canonical query := by rw [← Finset.sum_smul, sum, one_smul]
  refine ⟨region, fun point => (total point).1, fun point => (total point).2, opened, includes,
    contDiff_fst.comp regular, contDiff_snd.comp regular, ?_, ?_⟩
  · rintro _ ⟨query, member, rfl⟩
    have carrierMem : query.val ∈ inSpace surface := ⟨query, member, rfl⟩
    have hr := (reads query (includes carrierMem)).2
    have fixed := tube.foot_height (r := radius) le_rfl carrierMem (a := 0) (by simpa using tube.pos)
      (q := query) (by simp [normalPoint])
    exact ⟨(congrArg Prod.fst hr).trans fixed.1, (congrArg Prod.snd hr).trans fixed.2⟩
  · intro query member
    obtain ⟨enters, hr⟩ := reads query member
    have fiber := TubeData.foot_mem enters
    dsimp only
    rw [hr]
    exact ⟨fiber.1, fiber.2.2⟩

end Cartan.SheetWindowGeometry
