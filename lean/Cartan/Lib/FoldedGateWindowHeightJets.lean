import Cartan.Lib.FoldedGateLimitReadout
import Cartan.Lib.FoldedSheetImplicitJets

noncomputable section

open Set Filter Function Topology Metric Asymptotics
open scoped ContDiff

namespace Cartan.FoldedGateWindowHeightJets

open FoldedSheetJetConvergence FoldedSheetImplicitJets FoldedGateSheetLimits FoldedGateImages
  FoldedPhysicalRayReadout

theorem subsequence {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (smooth : SmoothSheetLimit surfaces limit) {subseq : ℕ → ℕ} (increasing : StrictMono subseq) :
    SmoothSheetLimit (surfaces ∘ subseq) limit := by
  refine ⟨smooth.1.comp increasing.tendsto_atTop, ?_⟩
  intro point member
  obtain ⟨window, charts, chart, region, present, tail, jets⟩ := smooth.2 point member
  exact ⟨window, charts ∘ subseq, chart, region, present, increasing.tendsto_atTop.eventually tail,
    fun order entourage near => increasing.tendsto_atTop.eventually (jets order entourage near)⟩

private theorem fixed_at {dim : ℕ} {surface : Surface dim} {window : Window dim} {chart : SheetMap dim}
    (present : window.Presents surface chart) {point : Vec (dim + 6)} (member : point ∈ Round.inSpace (surface : Set _))
    (inside : point ∈ window.region) : chart (window.coordinate point) = point ∧ window.coordinate point ∈ closedBall 0 1 := by
  obtain ⟨base, small, rfl⟩ := present.2.2 ⟨member, inside⟩
  rw [(present.2.1 base (closedBall_subset_ball (by norm_num) small)).2]
  exact ⟨rfl, small⟩

theorem recover {Base : Type} [NormedAddCommGroup Base] [NormedSpace ℝ Base] [CompleteSpace Base]
    {dim : ℕ} {base : Base} {path : Base × ℝ → Vec (dim + 6)} {height : Base → ℝ} {heights : ℕ → Base → ℝ}
    (pathSmooth : ∀ amount, ContDiffAt ℝ ∞ path (base, amount)) (heightCont : ContinuousAt height base)
    (heightReg : ∀ index, ContDiffAt ℝ ∞ (heights index) base)
    (value : Tendsto (fun index => heights index base) atTop (𝓝 (height base)))
    {surfaces : ℕ → Surface dim} {limit : Surface dim} (sheets : SmoothSheetLimit surfaces limit)
    (graphLimit : ∀ᶠ site in 𝓝 base, path (graph height site) ∈ Round.inSpace (limit : Set _))
    (graphSeq : ∀ index, ∀ᶠ site in 𝓝 base, path (graph (heights index) site) ∈ Round.inSpace (surfaces index : Set _))
    {read : Vec (dim + 6) → ℝ} (lip : LipschitzGerm read (path (graph height base)))
    (vanishes : ∀ᶠ point in 𝓝[Round.inSpace (limit : Set _)] (path (graph height base)), read point = 0)
    (vertical : ∀ᶠ amount in 𝓝 (height base), read (path (base, amount)) = amount - height base) :
    Jets heights height (fun _ => base) base := by
  let pivot := graph height base
  let params := fun index => graph (heights index) base
  let focus := path pivot
  have focusMem : focus ∈ Round.inSpace (limit : Set _) := graphLimit.self_of_nhds
  obtain ⟨point, inLimit, eqPoint⟩ := focusMem
  obtain ⟨window, charts, chart, inRegion, present, presents, convergence⟩ := sheets.2 point inLimit
  rw [eqPoint] at inRegion
  have member : focus ∈ Round.inSpace (limit : Set _) := graphLimit.self_of_nhds
  have fixed := fixed_at present member inRegion
  let coord := window.coordinate ∘ path
  let residual := fun (parametrization : SheetMap dim) => path - parametrization ∘ coord
  have baseSeq : Tendsto params atTop (𝓝 pivot) := tendsto_const_nhds.prodMk_nhds value
  have pathJets : Jets (fun _ => path) path params pivot := Jets.fixed (pathSmooth _) (.of_forall fun _ => pathSmooth _) baseSeq
  have coordJets := pathJets.comp (Jets.fixed window.coordinate_smooth.contDiffAt (.of_forall fun _ => window.coordinate_smooth.contDiffAt) pathJets.values)
  have chartJets := of_window fixed.2 coordJets.values present.1 (presents.mono fun _ hp => hp.1) convergence
  have resJets : Jets (fun index => residual (charts index)) (residual chart) params pivot := pathJets.sub (coordJets.comp chartJets)
  have resAt : residual chart pivot = 0 := sub_eq_zero.mpr fixed.1.symm
  have zero {field : Base → ℝ} {surface : Surface dim} {map : SheetMap dim} (continuity : ContinuousAt field base)
      (pres : window.Presents surface map) (region : path (graph field base) ∈ window.region)
      (image : ∀ᶠ site in 𝓝 base, path (graph field site) ∈ Round.inSpace (surface : Set _)) :
      residual map ∘ graph field =ᶠ[𝓝 base] (fun _ => 0) := by
    have cont : ContinuousAt (path ∘ graph field) base := (pathSmooth (field base)).continuousAt.comp
      (f := FoldedSheetImplicitJets.graph field) (continuousAt_id.prodMk continuity)
    filter_upwards [image, cont.tendsto.eventually (window.region_open.mem_nhds region)] with site mem inside
    exact sub_eq_zero.mpr (fixed_at pres mem inside).1.symm
  have noVert : differential (residual chart) pivot (0,1) ≠ 0 := by
    intro zeroVert
    have line : HasDerivAt (fun amount : ℝ => (base, amount)) (0,1) (height base) :=
      (hasDerivAt_const (height base) base).prodMk (hasDerivAt_id _)
    have rate := (resJets.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (height base) line
    change HasDerivAt (fun amount => residual chart (base, amount)) (differential (residual chart) pivot (0,1)) (height base) at rate
    rw [zeroVert] at rate
    have small := rate.isLittleO
    simp only [show residual chart (base, height base) = 0 from resAt, sub_zero, smul_zero] at small
    have lineLimit : Tendsto (fun amount => path (base, amount)) (𝓝 (height base)) (𝓝 focus) :=
      (pathSmooth _).continuousAt.tendsto.comp line.continuousAt.tendsto
    have readLimit : Tendsto (fun amount => coord (base, amount)) (𝓝 (height base)) (𝓝 (window.coordinate focus)) :=
      window.coordinate_smooth.continuous.continuousAt.tendsto.comp lineLimit
    have interior : window.coordinate focus ∈ ball 0 2 := closedBall_subset_ball (by norm_num) fixed.2
    have chartLimit : Tendsto chart (𝓝 (window.coordinate focus)) (𝓝[Round.inSpace (limit : Set _)] focus) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (present.1.contDiffAt (isOpen_ball.mem_nhds interior)).continuousAt.tendsto.mono_right
          (le_of_eq (congrArg nhds fixed.1))
      · filter_upwards [isOpen_ball.mem_nhds interior] with other ho using (present.2.1 other ho).1
    have images := chartLimit.comp readLimit
    obtain ⟨constant, region, near, estimate⟩ := lip
    have compare : (fun amount => amount - height base) =O[𝓝 (height base)] (fun amount => residual chart (base, amount)) := by
      apply isBigO_iff.mpr ⟨(constant : ℝ), ?_⟩
      filter_upwards [vertical, lineLimit.eventually near, images.eventually vanishes,
        (images.mono_right nhdsWithin_le_nhds).eventually near] with amount readEq first readZero second
      change read (chart (coord (base, amount))) = 0 at readZero
      simpa only [dist_eq_norm, readEq, readZero, sub_zero, residual, Pi.sub_apply, comp_apply] using
        estimate.dist_le_mul _ first _ second
    have bad : HasDerivAt id (0 : ℝ) (height base) := HasDerivAt.of_isLittleO (by
      simpa only [id_eq, smul_zero, sub_zero] using compare.trans_isLittleO small)
    exact zero_ne_one (bad.unique (hasDerivAt_id _))
  obtain ⟨slot, nonzero⟩ : ∃ slot, differential (residual chart) pivot (0,1) slot ≠ 0 := by
    by_contra! allZero
    exact noVert (by ext slot; exact allZero slot)
  let project := EuclideanSpace.proj slot (𝕜 := ℝ)
  have eqJets := resJets.comp (Jets.fixed project.contDiff.contDiffAt (.of_forall fun _ => project.contDiff.contDiffAt) resJets.values)
  have transverse : differential (project ∘ residual chart) pivot (0,1) ≠ 0 := by
    rw [differential, fderiv_comp pivot project.differentiableAt (resJets.smooth.differentiableAt (by simp)), project.fderiv]
    exact nonzero
  have limitZero : (project ∘ residual chart) ∘ graph height =ᶠ[𝓝 base] (fun _ => 0) :=
    (zero heightCont present inRegion graphLimit).mono fun site eqn => (congrArg project eqn).trans project.map_zero
  apply implicit_jets (.of_forall heightReg) (smooth_implicit heightCont eqJets.smooth limitZero transverse) value eqJets limitZero _ transverse
  filter_upwards [presents, pathJets.values.eventually (window.region_open.mem_nhds inRegion)] with index pres reg
  exact (zero (heightReg index).continuousAt pres reg (graphSeq index)).mono fun site eqn => (congrArg project eqn).trans project.map_zero

end Cartan.FoldedGateWindowHeightJets
