import Cartan.Spec.folded_gate_height_trace_stability
import Cartan.Lib.PlanarFieldTwoJetLimits
import Cartan.Lib.FoldedMeridianTraceJetLimits
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FiniteMeridianCurveTrace
import Cartan.Lib.PhysicalGraphPlacement

noncomputable section

open Function Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedHeightTraceStability

open Folded SharpContinuation FoldedCenterPreparation FoldedGateHeightLimits
open FoldedEndpointGraphChart SheetJetConvergence

set_option maxHeartbeats 800000
attribute [local irreducible] Folded.roundSection Folded.physicalAngularGraph

private theorem signed_label {label : ℝ} (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : label ∈ labels :=
  ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩

theorem graph_jets {moving : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube moving param)
    {rows : BandRows} (rowsReg : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {heights : ℕ → Field ℝ} {height : Field ℝ} (smooth : ∀ index, ChamberSmooth (heights index))
    (regular : ChamberSmooth height) (values : StripLimit heights height) (partials : ChamberTwoJetLimit heights height)
    {site : ℝ × ℝ} (inside : interior site.1 site.2) :
    let graph := physicalAngularGraph param (roundSection moving rows)
    (∀ index, ContDiffAt ℝ ∞ (uncurry (graph (heights index))) site) ∧
      ContDiffAt ℝ ∞ (uncurry (graph height)) site ∧
      JetsThrough atTop 2 (fun index => uncurry (graph (heights index))) (fun _ => site) (uncurry (graph height)) site := by
  let sectionMap := roundSection moving rows
  let coord := FoldedEndpointGraphChart.coordinates sectionMap
  let chart := FoldedEndpointGraphChart.tubeChart param sectionMap
  let pulled (field : Field ℝ) := uncurry field ∘ coord
  let input (field : Field ℝ) (point : ℝ × ℝ) := (point, pulled field point)
  have charts (value : ℝ) := chart_smooth positive tube rowsReg buffer (site := site) inside.1 (signed_label inside.2) value
  have coordReg : ContDiffAt ℝ ∞ coord site := (charts 0).1
  have chartReg (field : Field ℝ) : ContDiffAt ℝ ∞ chart (input field site) := (charts (pulled field site)).2
  have domain : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 (coord site) :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, inside.2⟩
  have regAt {field : Field ℝ} (reg : ChamberSmooth field) : ContDiffAt ℝ ∞ (uncurry field) (coord site) :=
    reg.contDiffAt domain
  have pullReg {field : Field ℝ} (reg : ChamberSmooth field) : ContDiffAt ℝ ∞ (pulled field) site :=
    (regAt reg).comp site coordReg
  have inputReg {field : Field ℝ} (reg : ChamberSmooth field) : ContDiffAt ℝ ∞ (input field) site :=
    contDiffAt_id.prodMk (pullReg reg)
  have germ (field : Field ℝ) : chart ∘ input field =ᶠ[𝓝 site] uncurry (physicalAngularGraph param sectionMap field) := by
    have near : Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
    filter_upwards [near] with point hit
    obtain ⟨unit, rangeEntry, _⟩ := sample_data tube rowsReg buffer point hit.1 (signed_label hit.2)
    exact (graph_sample sectionMap field point positive unit rangeEntry).symm
  have graphReg {field : Field ℝ} (reg : ChamberSmooth field) :
      ContDiffAt ℝ ∞ (uncurry (physicalAngularGraph param sectionMap field)) site :=
    ((chartReg field).comp site (inputReg reg)).congr_of_eventuallyEq (germ field).symm
  refine ⟨fun index => graphReg (smooth index), graphReg regular, ?_⟩
  have heightValues : Tendsto (fun index => uncurry (heights index) (coord site)) atTop (𝓝 (uncurry height (coord site))) :=
    (values (coord site).1).tendsto_at (x := coord site) ⟨Set.mem_Iic.mpr (le_refl _), signed_label inside.2⟩
  have heightJets := PlanarFieldTwoJetLimits.of_partials (fun index => regAt (smooth index)) (regAt regular) heightValues
    (partials.first (coord site).1 site.2 inside.2) (partials.second (coord site).1 site.2 inside.2)
  have pullJets : JetsThrough atTop 2 (fun index => pulled (heights index)) (fun _ => site) (pulled height) site :=
    JetsThrough.comp (inner := fun _ => coord) (outer := fun index => uncurry (heights index))
      heightJets (jetsThrough_fixed coordReg tendsto_const_nhds) (.of_forall fun _ => coordReg)
      (.of_forall fun index => regAt (smooth index)) coordReg (regAt regular)
  have inputJets : JetsThrough atTop 2 (fun index => input (heights index)) (fun _ => site) (input height) site :=
    PlanarFieldTwoJetLimits.with_base (fun index => pullReg (smooth index)) (pullReg regular) pullJets
  have chartJets := jetsThrough_fixed (order := 2) (chartReg height) inputJets.values
  exact (JetsThrough.comp (outer := fun _ => chart) chartJets inputJets (.of_forall fun index => inputReg (smooth index))
    (.of_forall fun index => chartReg (heights index)) (inputReg regular) (chartReg height)).congr_germs
    (.of_forall fun index => germ (heights index)) (germ height)

end Cartan.FoldedHeightTraceStability

namespace Cartan.Proof

open Folded SharpContinuation FoldedGateHeightLimits

attribute [local irreducible] Folded.roundSection Folded.physicalAngularGraph

set_option maxHeartbeats 800000 in
theorem folded_gate_height_trace_stability : Cartan.Spec.folded_gate_height_trace_stability := by
  intro moving dim rows param sectionMap positive tube caps buffer force times time heights height
    forceCont timesLimit smooth regular gate values partials equations beta label inside axis unitAxis
  let site : ℝ × ℝ := (beta, label)
  let graph := physicalAngularGraph param sectionMap
  have rowsReg := fun band => (caps band).1
  have size (logq angle : ℝ) (valid : angle ∈ labels) : |height logq angle| ≤ 1 / 2 ^ 18 :=
    (gate.1 logq angle valid).trans (by norm_num)
  have samples := FoldedEndpointPrincipalMeridian.regular positive tube rowsReg buffer regular size
  have sample := samples beta label inside
  have near : Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds inside
  have sphere : ∀ᶠ point in 𝓝 site, ‖uncurry (graph height) point‖ = 1 :=
    eventually_of_mem near fun point hit => (samples point.1 point.2 hit).2.1
  have rank := (FoldedEndpointPrincipalMeridian.immersed_graph positive tube rowsReg buffer regular size (site := site) inside).2
  have normalUnit := (FiniteMeridianCurveTrace.orthonormal_curves (graph height) (site := site) inside sample.1 rank sphere).1
  obtain ⟨smoothGraphs, smoothGraph, jets⟩ := FoldedHeightTraceStability.graph_jets positive tube rowsReg buffer
    smooth regular values partials (site := site) inside
  obtain ⟨first, second⟩ := PlanarFieldTwoJetLimits.partials_of_jets (site := site)
    (fields := fun index => graph (heights index)) (field := graph height) smoothGraphs smoothGraph jets
  have traceLimit := FoldedMeridianTraceJetLimits.trace_limit dim (site := site)
    (fields := fun index => graph (heights index)) (field := graph height) jets.values first second normalUnit
    sample.2.2.1 sample.2.2.2.1 sample.2.2.2.2
  have points : Tendsto (fun index => meridianPoint axis (graph (heights index) beta label)) atTop
      (𝓝 (meridianPoint axis (graph height beta label))) :=
    (PhysicalGraphPlacement.meridian axis unitAxis).continuous.continuousAt.tendsto.comp jets.values
  have rhs := ((tendsto_const_nhds (x := (1 : ℝ))).sub timesLimit).mul (forceCont.continuousAt.tendsto.comp points)
  exact tendsto_nhds_unique (traceLimit.congr fun index => equations index beta label inside axis unitAxis) rhs

end Cartan.Proof
