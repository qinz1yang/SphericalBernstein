import Cartan.Lib.LocalConeGraphCoordinates
import Cartan.Lib.DenseFrameGraphSmoothness
import Cartan.Lib.RoundSubmersionFiberPatch

noncomputable section

open Set Filter Manifold
open scoped ContDiff Topology Manifold InnerProductSpace

namespace Cartan.MinimalConeSphereRegularity

open Round EuclideanScalarGraphCoordinates SphericalConeCurveFrames LocalConeGraphCoordinates

theorem link_regular {dim : ℕ} {surface : Set (Vec (dim+2))} (unit : ∀ value ∈ surface, ‖value‖ = 1)
    {point : Vec (dim+2)} (member : point ∈ surface) (chart : GraphChart (dim+1) (cone surface) point)
    (smooth : ContDiffOn ℝ ∞ chart.graph chart.domain) : ∃ patch : Patch dim (dim+2), patch.At surface point := by
  let index := chart.index
  let level := fun value : Vec (dim+2) => value index - chart.graph (drop index value)
  let constraint := fun value : Vec (dim+2) => (level value, ‖value‖^2)
  have coneMem : point ∈ cone surface := ⟨point, member, 1, zero_lt_one, one_smul _ _⟩
  have zero : level point = 0 := sub_eq_zero.mpr (chart.equation _ ⟨coneMem, chart.inRegion⟩)
  have reg (value) (inside : drop index value ∈ chart.domain) : ContDiffAt ℝ ∞ level value :=
    (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.contDiffAt.sub ((smooth.contDiffAt (chart.openDomain.mem_nhds inside)).comp _
      (drop index).contDiff.contDiffAt)
  have pointUnit := unit point member
  have inside := (drop index).continuous.continuousAt.eventually (chart.openDomain.eventually_mem chart.inDomain)
  have pairReg : ∀ᶠ value in 𝓝 point, ContDiffAt ℝ ∞ constraint value := inside.mono fun value hv =>
    (reg value hv).prodMk (contDiff_norm_sq ℝ).contDiffAt
  have radial (scale : ℝ) (positive : 0 < scale) : scale • point ∈ cone surface := ⟨point, member, scale, positive, rfl⟩
  have inLink (value) (belongs : value ∈ cone surface) (normOne : ‖value‖ = 1) : value ∈ surface := by
    obtain ⟨foot, footMem, radius, pos, rfl⟩ := belongs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos pos, unit _ footMem, mul_one] at normOne
    simpa [normOne] using footMem
  have fiber : ∀ᶠ value in 𝓝 point, value ∈ surface ↔ constraint value = constraint point := by
    filter_upwards [inside, chart.openRegion.eventually_mem chart.inRegion] with value baseInside regionInside
    constructor
    · intro valueMem
      have coned : value ∈ cone surface := ⟨value, valueMem, 1, zero_lt_one, one_smul _ _⟩
      exact Prod.ext ((sub_eq_zero.mpr (chart.equation _ ⟨coned, regionInside⟩)).trans zero.symm)
        (by change ‖value‖^2 = ‖point‖^2; rw [unit _ valueMem, pointUnit])
    · intro eqn
      have heights : value index - chart.graph (drop index value) = 0 := (congrArg Prod.fst eqn).trans zero
      have placed := (chart.values _ baseInside).1
      rw [← sub_eq_zero.mp heights, insert_drop] at placed
      apply inLink value placed
      have sqn : ‖value‖^2 = ‖point‖^2 := congrArg Prod.snd eqn
      rw [pointUnit] at sqn; nlinarith [norm_nonneg value]
  have levelDiff := (reg point chart.inDomain).differentiableAt (by simp)
  have vertical : fderiv ℝ level point (axis index) = 1 := by
    have graphDiff := (smooth.contDiffAt (chart.openDomain.mem_nhds chart.inDomain)).differentiableAt (by simp)
    have h : fderiv ℝ level point = EuclideanSpace.proj index - (fderiv ℝ chart.graph (drop index point)).comp (drop index) :=
      ((EuclideanSpace.proj index (𝕜 := ℝ)).hasFDerivAt.sub (graphDiff.hasFDerivAt.comp point (drop index).hasFDerivAt)).fderiv
    rw [h, sub_apply, ContinuousLinearMap.comp_apply, drop_vertical, map_zero, sub_zero]; simp [axis]
  let line := fun step : ℝ => point + step • point
  have lineDer : HasDerivAt line point 0 := by simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const point).const_add point
  have start : line 0 = point := by simp [line]
  have flat : level ∘ line =ᶠ[𝓝 0] fun _ => 0 := by
    have nearby : ∀ᶠ step in 𝓝 0, line step ∈ chart.region := lineDer.continuousAt.eventually (start.symm ▸ chart.openRegion.eventually_mem chart.inRegion)
    filter_upwards [nearby, Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with step regionMem positive
    have inCone : line step ∈ cone surface := by
      change point + step • point ∈ cone surface
      simpa [add_smul] using radial (1+step) (by change -1 < step at positive; linarith)
    exact sub_eq_zero.mpr (chart.equation _ ⟨inCone, regionMem⟩)
  have lineAt : DifferentiableAt ℝ level (line 0) := start.symm ▸ levelDiff
  have rayZero := ((lineAt.hasFDerivAt.comp_hasDerivAt 0 lineDer).congr_of_eventuallyEq flat.symm).unique (hasDerivAt_const (0 : ℝ) 0)
  rw [start] at rayZero
  have jac := (levelDiff.hasFDerivAt.prodMk (hasStrictFDerivAt_norm_sq point).hasFDerivAt).fderiv
  apply patchAtSubmersionFiber (constraint := constraint) (by simp [Module.finrank_prod]) pairReg fiber
  rintro ⟨first, second⟩
  let a := axis index
  let b := (second - first * (2 * inner ℝ point a)) / 2
  refine ⟨first • a + b • point, ?_⟩
  change fderiv ℝ (fun value => (level value, ‖value‖^2)) point _ = _
  rw [jac]; apply Prod.ext
  · change fderiv ℝ level point _ = _; rw [map_add, map_smul, map_smul, vertical, rayZero]; simp
  · change 2 • inner ℝ point (first • a + b • point) = second
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, pointUnit]
    dsimp only [b]; norm_num; ring

theorem regular_of_dense_frames {dim : ℕ} {position : Sphere dim → Sphere (dim+1)}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim+1)) 2 position) {sample : Set (Vec (dim+2))}
    (inside : sample ⊆ inSpace (range position)) (dense : inSpace (range position) ⊆ closure sample)
    (frames : ∀ point ∈ sample, SphericalMinimalCurveFrame.HasFrame dim (inSpace (range position)) point) :
    Regular dim (inSpace (range position)) := by
  let surface := inSpace (range position)
  have unit (value) (member : value ∈ surface) : ‖value‖ = 1 := by
    obtain ⟨point, _, rfl⟩ := member; exact mem_sphere_zero_iff_norm.mp point.property
  have allFrames : ∀ value ∈ cone sample, FlatFrame (dim+1) (cone surface) value := by
    rintro _ ⟨point, member, radius, pos, rfl⟩; exact cone_frame unit (inside member) (frames point member) pos
  intro point member
  obtain ⟨chart⟩ := cone_chart embedding member
  apply link_regular unit member chart
  exact DenseFrameGraphSmoothness.smooth_on_chart (by omega) (cone_closure dense) allFrames chart.index chart.openDomain chart.openRegion
    chart.regular chart.values chart.equation

end Cartan.MinimalConeSphereRegularity
