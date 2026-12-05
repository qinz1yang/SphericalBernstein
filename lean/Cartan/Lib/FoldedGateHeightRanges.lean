import Cartan.Lib.FoldedGateHeightSubsequence
import Cartan.Lib.FoldedGateImages
import Cartan.Lib.FoldedLogOrbitPatches
import Cartan.Lib.FoldedMatrixAmbientBlocks

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGateHeightRanges

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights FoldedLogMeridianModel
  FoldedLogOrbitPatches FoldedGateHeightSubsequence FoldedGateImages

set_option maxHeartbeats 1400000

private theorem norm_insert_zero (value : Vec 3) : ‖FoldedLogMeridianModel.insert (value, 0)‖ = ‖value‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq, mul_zero, add_zero] using inner_insert value value 0 0

theorem model_dist (param : ℝ) (sectionMap : Field (Vec 4)) (first second : Field ℝ) (time label : ℝ) :
    dist (model param sectionMap first time label) (model param sectionMap second time label) =
      |radius param time| * dist (ray (sectionSlice sectionMap) first time label)
        (ray (sectionSlice sectionMap) second time label) := by
  simp only [model, lift, dist_eq_norm, ← map_sub, Prod.mk_sub_mk, sub_self, norm_insert_zero,
    ← smul_sub, norm_smul, Real.norm_eq_abs]

private theorem parallel_dist {points : Field (Vec 3)} {time label : ℝ} (unit : ‖points time label‖ = 1)
    (normal : ‖sliceNormal points time label‖ = 1) (first second : ℝ) :
    dist (parallelSlice points time label first) (parallelSlice points time label second) ≤ 2 * dist first second := by
  unfold parallelSlice
  calc
    _ ≤ dist (Real.cos first • points time label) (Real.cos second • points time label) +
        dist (Real.sin first • sliceNormal points time label) (Real.sin second • sliceNormal points time label) :=
      dist_add_add_le ..
    _ ≤ _ := by
      simp only [dist_eq_norm, ← sub_smul, norm_smul, unit, normal, mul_one, Real.norm_eq_abs]
      linarith [Real.abs_cos_sub_cos_le first second, Real.abs_sin_sub_sin_le first second]

theorem uniform_models {data : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {heights : ℕ → Field ℝ} {height : Field ℝ}
    (boxes : OnRadiusBoxes heights height) : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ index in atTop,
      ∀ time label, label ∈ labels → dist (model param (roundSection data rows) (heights index) time label)
        (model param (roundSection data rows) height time label) ≤ epsilon := by
  let points := sectionSlice (roundSection data rows)
  intro epsilon positive
  let top := 2 * √param / epsilon
  filter_upwards [boxes top (epsilon / 2) (by positivity)] with index estimate time label valid
  have radPos := radius_pos hp time
  have axPos := axis_pos hp time
  have unit := unit_weights hp time
  have radLe : radius param time ≤ 1 := by nlinarith [sq_nonneg (axis param time)]
  have axisLe : axis param time ≤ 1 := by nlinarith [sq_nonneg (radius param time)]
  rw [model_dist, abs_of_pos radPos]
  by_cases small : Real.exp time ≤ top
  · have chord := parallel_dist (FoldedEndpointAngularFrame.log_slice tube regular buffer time valid).2
        (FoldedEndpointAngularFrame.log_normal tube regular buffer time valid).2.1 (heights index time label) (height time label)
    apply (mul_le_mul_of_nonneg_right radLe dist_nonneg).trans
    rw [one_mul]
    exact chord.trans (by linarith [estimate time label small valid])
  · have turnUnit (field : Field ℝ) : ‖ray points field time label‖ = 1 :=
      FoldedEndpointAngularFrame.parallel_unit tube regular buffer time valid _
    have chord : dist (ray points (heights index) time label) (ray points height time label) ≤ 2 := by
      simpa only [turnUnit, one_add_one_eq_two] using
        dist_le_norm_add_norm (ray points (heights index) time label) (ray points height time label)
    have scale : radius param time * Real.exp time ≤ √param := by
      rw [radius, Real.exp_neg]
      calc
        _ = √param * axis param time := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) axisLe
    apply (mul_le_mul_of_nonneg_left chord radPos.le).trans
    apply le_of_mul_le_mul_right (a := Real.exp time) _ (Real.exp_pos _)
    have high := (div_lt_iff₀ positive).mp (lt_of_not_ge small : 2 * √param / epsilon < Real.exp time)
    linarith only [scale, high, mul_comm (Real.exp time) epsilon,
      show radius param time * 2 * Real.exp time = 2 * (radius param time * Real.exp time) by ring]

private theorem match_orbit {dim : ℕ} {first second : Vec 4} (unit : ‖second‖ = 1)
    {point : Sphere (dim + 5)} (member : point ∈ meridianOrbit dim first) :
    ∃ other ∈ meridianOrbit dim second, dist point other = dist first second := by
  obtain ⟨direction, axisUnit, rotation, placed⟩ := member
  let next := act rotation 1 (meridianPoint direction second)
  have sphereMem : next ∈ sphere (0 : Vec (dim + 6)) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact (FoldedMatrixAmbientBlocks.norm_act_meridian rotation direction axisUnit second).trans unit
  refine ⟨⟨next, sphereMem⟩, ⟨direction, axisUnit, rotation, rfl⟩, ?_⟩
  change dist point.val next = dist first second
  rw [placed]
  exact FoldedOrbitChordTransfer.same_frame_placed rotation axisUnit first second

attribute [local irreducible] roundSection model

theorem graphRange_limit {moving : MovingData} {dim : ℕ} {rows : BandRows} (hp : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection moving rows)) {heights : ℕ → Field ℝ} {height : Field ℝ}
    (boxes : OnRadiusBoxes heights height) {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (images : ∀ index, (surfaces index : Set _) = graphRange dim (roundSection moving rows) (heights index))
    (converges : Tendsto surfaces atTop (𝓝 limit)) : (limit : Set _) = graphRange dim (roundSection moving rows) height := by
  let sectionMap := roundSection moving rows
  let field := model (parameter dim) sectionMap
  let candidate : Surface dim := ⟨graphRange dim sectionMap height, isClosed_closure.isCompact⟩
  have modelUnit (value : Field ℝ) (site : ℝ × ℝ) (mem : site ∈ signedStrip) : ‖uncurry (field value) site‖ = 1 :=
    model_unit hp tube regular buffer value site mem
  have closeSets {first second : Field ℝ} {delta : ℝ} (bound : ∀ time label, label ∈ labels →
      dist (field first time label) (field second time label) ≤ delta) :
      ∀ point ∈ orbits dim (field first) signedStrip, ∃ other ∈ orbits dim (field second) signedStrip,
        edist point other ≤ ENNReal.ofReal delta := by
    rintro point ⟨site, mem, member⟩
    obtain ⟨other, hother, same⟩ := match_orbit (modelUnit second site mem) member
    refine ⟨other, ⟨site, mem, hother⟩, ?_⟩
    rw [edist_dist, same]
    exact ENNReal.ofReal_le_ofReal (bound site.1 site.2 mem.2)
  have toCandidate : Tendsto surfaces atTop (𝓝 candidate) := by
    apply EMetric.tendsto_nhds.mpr
    intro epsilon positive
    obtain ⟨delta, dpos, dlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp positive
    have pos : 0 < (delta : ℝ) := by exact_mod_cast dpos
    filter_upwards [uniform_models hp tube regular buffer boxes delta pos] with index bound
    apply lt_of_le_of_lt _ dlt
    rw [TopologicalSpace.Compacts.edist_eq, images, show (candidate : Set _) = graphRange dim sectionMap height from rfl,
      graph_closure hp tube buffer, graph_closure hp tube buffer, hausdorffEDist_closure]
    have reverse (time label : ℝ) (valid : label ∈ labels) := (dist_comm _ _).trans_le (bound time label valid)
    simpa using hausdorffEDist_le_of_mem_edist (closeSets bound) (closeSets reverse)
  exact congrArg (fun surface : Surface dim => (surface : Set (Sphere (dim + 5)))) (tendsto_nhds_unique converges toCandidate)

end Cartan.FoldedGateHeightRanges
