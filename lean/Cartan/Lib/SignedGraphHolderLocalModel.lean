import Cartan.Lib.NormalGraphHolderTraceKernel
import Cartan.Lib.SignedGraphReadingTransport
import Cartan.Lib.HolderCompactSuperposition

noncomputable section

open Set Filter Topology
open scoped ContDiff NNReal

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3000000

namespace Cartan.SignedGraphHolderLocalModel

open Round SignedNormalHolderChart FoldedGateNormalChart PhysicalHolderJetBounds
open SignedGraphResidualReadout NormalGraphHolderTraceKernel HolderCompactSuperposition

private theorem compact_model {dim : ℕ} {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {field : Vec dim → Target} {point : Vec dim} (reg : ContDiffAt ℝ 3 field point) :
    ∃ model : Vec dim → Target, ContDiff ℝ 3 model ∧ HasCompactSupport model ∧ model =ᶠ[𝓝 point] field := by
  obtain ⟨radius, pos, good⟩ := Metric.mem_nhds_iff.mp (reg.eventually (by decide))
  let cut : ContDiffBump point := ⟨radius/4, radius/2, by linarith, by linarith⟩
  refine ⟨fun x => cut x • field x, contDiff_iff_contDiffAt.mpr (fun x => ?_), cut.hasCompactSupport.smul_right, ?_⟩
  · by_cases within : x ∈ tsupport cut
    · have mem : x ∈ Metric.closedBall point (radius/2) := cut.tsupport_eq ▸ within
      exact cut.contDiffAt.smul (good (Metric.closedBall_subset_ball (by linarith) mem))
    · apply (contDiffAt_const (c := (0 : Target))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp within] with y hy
      simp [show cut y = 0 from hy]
  · filter_upwards [cut.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self cut.rIn_pos)] with x hx
    simp [show cut x = 1 from hx]

variable {dim : ℕ} {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {force : Vec (dim+6) → ℝ}

def LocalModel (collar : Collar dim surface) (normal : Vec (dim+6) → Vec (dim+6)) (force : Vec (dim+6) → ℝ)
    (clock : ℝ) (region : Set (Vec (dim+6))) : Prop :=
  ∃ model : ℝ × collar.sections 2 → Ambient dim 0, ContDiffAt ℝ 1 model (clock, 0) ∧
    ∀ᶠ pair in 𝓝 (clock, (0 : collar.sections 2)), ∀ x ∈ region, ∀ patch : Patch (dim+4) (dim+6),
      patch.At (inSpace surface) (collar.foot x) →
        valueMap (model pair) x = reading patch normal force pair.1 (collar.rep pair.2)

theorem near_foot (hyp : SignedHypersurface dim surface normal) (smooth : ContDiff ℝ ∞ force)
    (collar : Collar dim surface) (clock : ℝ) (origin : Vec (dim+6)) (inside : origin ∈ collar.region) :
    ∃ region : Set (Vec (dim+6)), IsOpen region ∧ origin ∈ region ∧ LocalModel collar normal force clock region := by
  let point := collar.foot origin
  obtain ⟨patch, here⟩ := hyp.closed.2.2 point (collar.maps inside)
  obtain ⟨dom, member, param⟩ := here.2
  obtain ⟨coord, atBase, coordReg, retract⟩ := here.coordinateRetraction
  obtain ⟨chart, chartReg, _, chartGerm⟩ := compact_model (here.smoothAt.of_le (by simp))
  obtain ⟨normals, normalReg, _, normalGerm⟩ := compact_model ((hyp.unit.1 _ _ here).of_le (by simp))
  obtain ⟨loc, locReg, locSupp, locGerm⟩ := compact_model ((coordReg.comp origin collar.footSmooth.contDiffAt).of_le (by simp))
  obtain ⟨cap, lip⟩ := HolderSuperpositionDifferentiability.compact_lipschitz (locReg.of_le (by decide)) locSupp
  let bounded := insert 0 (loc '' tsupport loc)
  have compact : IsCompact bounded := (locSupp.image locReg.continuous).insert 0
  have maps (x) : loc x ∈ bounded := by
    by_cases zero : loc x = 0
    · exact Or.inl zero
    · exact Or.inr (mem_image_of_mem _ (subset_tsupport _ zero))
  obtain ⟨data, dataReg, values⟩ := PhysicalEulerChartSampling.data_family chart normals chartReg normalReg lip compact maps
  let Param := ℝ × collar.sections 2
  let take : Param →L[ℝ] ℝ × Ambient dim 2 := (ContinuousLinearMap.fst ℝ ℝ (collar.sections 2)).prod
    ((collar.sections 2).subtypeL.comp (ContinuousLinearMap.snd ..))
  let full := data ∘ take
  let center : Param := (clock, 0)
  have fullReg : ContDiffAt ℝ 1 full center := (dataReg.comp take.contDiff).contDiffAt.of_le (by simp)
  have valueAt (pair : Param) (x : Vec (dim+6)) : full pair x =
      sampled chart normals pair.1 (collar.rep pair.2 ∘ chart) (loc x) := values (take pair) x
  have locBase : loc origin = patch.base := locGerm.eq_of_nhds.trans atBase
  have footNear : Tendsto collar.foot (𝓝 origin) (𝓝[inSpace surface] point) :=
    tendsto_nhdsWithin_iff.mpr ⟨collar.footSmooth.continuous.continuousAt, eventually_of_mem (collar.openRegion.mem_nhds inside) fun _ hx => collar.maps hx⟩
  have locNear : Tendsto loc (𝓝 origin) (𝓝 patch.base) := locBase ▸ locReg.continuous.continuousAt.tendsto
  have localData : ∀ᶠ x in 𝓝 origin, (⟨patch.chart,loc x⟩ : Patch (dim+4) (dim+6)).At (inSpace surface) (collar.foot x) ∧
      chart =ᶠ[𝓝 (loc x)] patch.chart ∧ normals =ᶠ[𝓝 (loc x)] normal ∘ patch.chart := by
    filter_upwards [footNear.eventually retract, locGerm, locNear.eventually (param.1.mem_nhds member),
      locNear.eventually chartGerm.eventuallyEq_nhds, locNear.eventually normalGerm.eventuallyEq_nhds] with x fix locEq hx hc hn
    exact ⟨⟨(congrArg patch.chart locEq).trans fix, dom, hx, param⟩, hc, hn⟩
  have goodBase : full center origin ∈ safe (dim+4) (dim+6) := by
    rw [valueAt, locBase]
    change sampled chart normals clock 0 patch.base ∈ _
    apply safe_zero (chartReg.of_le (by decide)).contDiffAt (normalReg.of_le (by decide)).contDiffAt
    · rw [chartGerm.fderiv_eq]; exact here.derivative_injective
    · have unit := hyp.unit.2 _ _ here
      have normEq : normals patch.base = normal point := normalGerm.eq_of_nhds.trans (congrArg normal here.1)
      refine ⟨normEq ▸ unit.1, ?_, fun idx => ?_⟩
      · change inner ℝ (chart patch.base) (normals patch.base) = 0
        rw [chartGerm.eq_of_nhds, normEq]; exact unit.2.1
      · rw [PatchJets.first_congr chartGerm idx, normEq]; exact unit.2.2 idx
  have cont : Continuous (PhysicalHolderAmbient.contDiffHolderSpaceFun (full center)) :=
    (contDiff_iff_contDiffAt.mpr fun x => (full center).2.1.1 x (mem_univ _)).continuous
  have goodNear : ∀ᶠ x in 𝓝 origin, full center x ∈ safe (dim+4) (dim+6) := cont.continuousAt (safe_open.mem_nhds goodBase)
  obtain ⟨radius, positive, sub⟩ := Metric.mem_nhds_iff.mp (goodNear.and localData)
  let radius' := radius / 2
  have small : Metric.closedBall origin radius' ⊆ Metric.ball origin radius := Metric.closedBall_subset_ball (half_lt_self positive)
  obtain ⟨model, modelReg, agrees⟩ := local_superposition full fullReg (Metric.closedBall origin radius')
    (isCompact_closedBall ..) safe_open (fun x hx => (sub (small hx)).1) (value_smooth smooth)
  refine ⟨Metric.ball origin radius', Metric.isOpen_ball, Metric.mem_ball_self (half_pos positive), model, modelReg, ?_⟩
  filter_upwards [agrees] with pair good x hx target atTarget
  have inBall := Metric.ball_subset_closedBall hx
  obtain ⟨atSource, originalChart, originalNormal⟩ := (sub (small inBall)).2
  obtain ⟨safeData, modelEq⟩ := good x inBall
  rw [valueAt] at safeData modelEq
  let height := collar.rep pair.2
  have hReg : ContDiff ℝ 2 height := contDiffOn_univ.mp (jetBound_norm pair.2.val).regular
  have graphReg := hReg.contDiffAt.comp (loc x) (chartReg.of_le (by decide : (2 : ℕ∞ω) ≤ 3)).contDiffAt
  have formula := value_sampled (chartReg.of_le (by decide)).contDiffAt (normalReg.of_le (by decide)).contDiffAt graphReg force pair.1
  have rank := rank_of_safe (chartReg.of_le (by decide)).contDiffAt (normalReg.of_le (by decide)).contDiffAt graphReg safeData
  have graphGerm : graphChart chart normals (height ∘ chart) =ᶠ[𝓝 (loc x)]
      graphChart patch.chart (normal ∘ patch.chart) (height ∘ patch.chart) := by
    filter_upwards [originalChart, originalNormal] with y hc hn
    simp only [graphChart, Function.comp_apply, hc, hn]
  let source : Patch (dim+4) (dim+6) := ⟨patch.chart,loc x⟩
  have origRank : Function.Injective (fderiv ℝ (graphChart patch.chart (normal ∘ patch.chart) (height ∘ patch.chart)) (loc x)) :=
    (graphGerm.fderiv_eq (𝕜 := ℝ)) ▸ rank
  have transition := SignedGraphReadingTransport.reading_agrees (force := force) hyp atSource atTarget hReg.contDiffAt pair.1 origRank
  apply modelEq.trans (formula.trans _)
  refine Eq.trans ?_ transition.symm
  change NormalGraphTraceTransport.oriented (graphChart chart normals (height ∘ chart)) (loc x)
      (normalDirection (chart (loc x)) (normals (loc x)) (height (chart (loc x)))) - _ = reading source normal force pair.1 height
  rw [NormalGraphTraceTransport.oriented_germ graphGerm]
  simp only [reading, source, graphTrace, graphNormal, NormalGraphTraceTransport.oriented,
    originalChart.eq_of_nhds, originalNormal.eq_of_nhds, Function.comp_apply]

end Cartan.SignedGraphHolderLocalModel
