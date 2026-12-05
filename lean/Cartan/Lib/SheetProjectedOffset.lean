import Cartan.Lib.SheetNearIdentity
import Cartan.Lib.SheetJetOperations
import Cartan.Lib.SheetWindowRetraction

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.SheetProjectedOffset

open FoldedGateImages FoldedGateSheetLimits SheetWindowRetraction SheetJetConvergence

theorem local_offset {dim : ℕ} {surfaces : ℕ → Surface dim} {limit : Surface dim}
    (sheets : SmoothSheetLimit surfaces limit) {foot : Vec (dim+6) → Vec (dim+6)}
    {angle : Vec (dim+6) → ℝ} (footSmooth : ContDiff ℝ ∞ foot) (angleSmooth : ContDiff ℝ ∞ angle)
    (fixed : EqOn foot id (carrier limit)) (zero : ∀ query ∈ carrier limit, angle query = 0)
    (lands : ∀ᶠ index in atTop, MapsTo foot (carrier (surfaces index)) (carrier limit))
    (offset : ℕ → Vec (dim+6) → ℝ)
    (reads : ∀ᶠ index in atTop, ∀ query ∈ carrier (surfaces index), offset index (foot query) = angle query)
    (point : Vec (dim+6)) (member : point ∈ carrier limit) :
    ∃ (region : Set (Vec (dim+6))) (fields : ℕ → Vec (dim+6) → ℝ),
      IsOpen region ∧ point ∈ region ∧ (∀ query ∈ region, ConvergesAt atTop fields 0 query) ∧
      ∀ᶠ index in atTop, EqOn (fields index) (offset index) (carrier limit ∩ region) := by
  obtain ⟨site, onLimit, rfl⟩ := member
  have member : site.val ∈ carrier limit := ⟨site, onLimit, rfl⟩
  obtain ⟨window, charts, chart, inside, present, presentations, uniformly⟩ := sheets.2 site onLimit
  let center := window.coordinate site.val
  let project := window.coordinate ∘ foot
  let maps := fun index => project ∘ charts index
  obtain ⟨centerInner, chartCenter⟩ := chart_read present member inside
  change chart center = site.val at chartCenter
  let domain : Set (Vec (dim+4)) := ball 0 (3/2 : ℝ) ∩ {base | foot (chart base) ∈ window.region}
  have midToOuter : ball (0 : Vec (dim+4)) (3/2 : ℝ) ⊆ ball 0 2 := ball_subset_ball (by norm_num)
  have domainOpen : IsOpen domain := by
    exact (footSmooth.continuous.comp_continuousOn (present.1.continuousOn.mono midToOuter)).isOpen_inter_preimage
      isOpen_ball window.region_open
  have centerMem : center ∈ domain := ⟨closedBall_subset_ball (by norm_num) centerInner, by
    change foot (chart center) ∈ window.region
    rw [chartCenter, fixed member]; exact inside⟩
  have chartConv (base : Vec (dim+4)) (hb : base ∈ domain) : ConvergesAt atTop charts chart base := by
    have neighborhood := isOpen_ball.mem_nhds (midToOuter hb.1)
    apply convergesAt_of_uniform (mem_of_superset (isOpen_ball.mem_nhds hb.1) ball_subset_closedBall)
      (present.1.contDiffAt neighborhood) _ uniformly
    filter_upwards [tendsto_fst.eventually presentations, tendsto_snd.eventually neighborhood] with sample pres hm
    exact pres.1.contDiffAt (isOpen_ball.mem_nhds hm)
  have coordEq : EqOn (project ∘ chart) id domain := by
    intro base hb
    obtain ⟨onSheet, read⟩ := present.2.1 base (midToOuter hb.1)
    simpa [project, Function.comp_def, fixed onSheet] using read
  have mapConv (base : Vec (dim+4)) (hb : base ∈ domain) : ConvergesAt atTop maps id base := by
    apply ((convergesAt_global project (window.coordinate_smooth.comp footSmooth)).comp (chartConv base hb)).congr_germs
    · exact .of_forall fun _ => .refl _ _
    · exact Filter.mem_of_superset (domainOpen.mem_nhds hb) (fun _ h => coordEq h)
  obtain ⟨radius, positive, fits⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (domainOpen.mem_nhds centerMem)
  obtain ⟨back, _, inverse, inverseConv⟩ := inverse_on_inner_ball positive fun base hb => mapConv base (fits hb)
  let region := window.region ∩ window.coordinate ⁻¹' ball center (radius / 8)
  let fields := fun index => angle ∘ charts index ∘ back index ∘ window.coordinate
  have openRegion : IsOpen region := window.region_open.inter (isOpen_ball.preimage window.coordinate_smooth.continuous)
  have innerDomain : ball center (radius / 8) ⊆ domain :=
    fun _ hb => fits (ball_subset_closedBall (ball_subset_ball (by linarith) hb))
  refine ⟨region, fields, openRegion, ⟨inside, mem_ball_self (by positivity)⟩, ?_, ?_⟩
  · intro query hq
    have coordConv := convergesAt_global (along := (atTop : Filter ℕ)) (point := query) window.coordinate window.coordinate_smooth
    have preConv := (inverseConv _ hq.2).comp coordConv
    have compose := (convergesAt_global angle angleSmooth).comp ((chartConv _ (innerDomain hq.2)).comp preConv)
    apply compose.congr_germs (.of_forall fun _ => .refl _ _) _
    filter_upwards [openRegion.mem_nhds hq] with other ho
    exact zero _ (present.2.1 _ (midToOuter (innerDomain ho.2).1)).1
  · have feetNear : ∀ᶠ index in atTop, ∀ base ∈ closedBall center radius,
        foot (charts index base) ∈ window.region := by
      apply eventually_on_compact (isCompact_closedBall _ _)
      intro base hb
      exact (footSmooth.continuous.continuousAt.tendsto.comp (chartConv base (fits hb)).values).eventually
        (window.region_open.mem_nhds (fits hb).2)
    filter_upwards [inverse, presentations, lands, reads, feetNear] with index solve pres land read stays
    intro query hq
    let base := back index (window.coordinate query)
    obtain ⟨baseIn, coord⟩ := solve _ hq.2.2
    have closed : base ∈ closedBall center radius := ball_subset_closedBall baseIn
    have onSheet := (pres.2.1 base (midToOuter (fits closed).1)).1
    have footEq : foot (charts index base) = query := by
      have first := (chart_read present (land onSheet) (stays base closed)).2
      have second := (chart_read present hq.1 hq.2.1).2
      exact first.symm.trans ((congrArg chart coord).trans second)
    exact (read _ onSheet).symm.trans (congrArg (offset index) footEq)

end Cartan.SheetProjectedOffset
