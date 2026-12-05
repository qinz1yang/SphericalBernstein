import Cartan.Lib.FoldedSheetImplicitJets
import Cartan.Lib.FoldedEndpointPrincipalMeridian
import Cartan.Lib.FoldedEndpointMeridianTrace
import Cartan.Lib.FoldedMeridianCofactor

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedGatePhysicalJetLimit

open Folded FoldedCenterPreparation SharpContinuation FoldedSheetJetConvergence PhysicalChamberJets
  FoldedEndpointGraphChart FoldedMeridianCofactor

set_option maxHeartbeats 1200000

attribute [local irreducible] roundSection sectionSlice physicalAngularGraph sectionBeta

theorem coordinate_first {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {fields : ℕ → Field Space} {field : Field Space} {site : ℝ × ℝ}
    (jets : Jets (fun index => uncurry (fields index)) (uncurry field) (fun _ => site) site) (slot : Fin 2) :
    Tendsto (fun index => derivAxis slot (fields index) site.1 site.2) atTop (𝓝 (derivAxis slot field site.1 site.2)) := by
  rw [axis_eq_fderiv (jets.smooth.differentiableAt (by simp))]
  apply (jets.first (tendsto_const_nhds (x := axis slot))).congr'
  filter_upwards [jets.eventually_smooth] with index hs using (axis_eq_fderiv (hs.differentiableAt (by simp)) slot).symm

theorem coordinate_second {fields : ℕ → Field (Vec 4)} {field : Field (Vec 4)} {site : ℝ × ℝ}
    (jets : Jets (fun index => uncurry (fields index)) (uncurry field) (fun _ => site) site) (row col : Fin 2) :
    Tendsto (fun index => derivAxis row (derivAxis col (fields index)) site.1 site.2) atTop
      (𝓝 (derivAxis row (derivAxis col field) site.1 site.2)) := by
  rw [second_axis_eq (jets.smooth.of_le (by simp))]
  apply (jets.second (tendsto_const_nhds (x := axis row)) (tendsto_const_nhds (x := axis col))).congr'
  filter_upwards [jets.eventually_smooth] with index hs using (second_axis_eq (hs.of_le (by simp)) row col).symm

theorem sample_jets {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection moving rows))
    {heights : ℕ → Field ℝ} {height : Field ℝ} {source : ℝ × ℝ} (inside : interior source.1 source.2)
    (localJets : let site := FoldedEndpointGraphChart.coordinates (roundSection moving rows) source
      Jets (fun index => uncurry (heights index)) (uncurry height) (fun _ => site) site) :
    let physical := physicalAngularGraph param (roundSection moving rows)
    Jets (fun index => uncurry (physical (heights index))) (uncurry (physical height)) (fun _ => source) source := by
  let sectionMap := roundSection moving rows
  let coord := FoldedEndpointGraphChart.coordinates sectionMap
  let site := coord source
  let physical := physicalAngularGraph param sectionMap
  have valid {label : ℝ} (h : label ∈ Ioo 0 (Real.pi / 6)) : label ∈ labels := ⟨by linarith [h.1, Real.pi_pos], h.2.le⟩
  have chartReg := fun amount => chart_smooth hp tube regular buffer (site := source) inside.1 (valid inside.2) amount
  have cJets : Jets (fun _ => coord) coord (fun _ => source) source :=
    Jets.fixed (chartReg 0).1 (.of_forall fun _ => (chartReg 0).1) tendsto_const_nhds
  have hJets := cJets.comp localJets
  have gJets := FoldedSheetImplicitJets.Jets.graph hJets tendsto_const_nhds
  have composed := gJets.comp (Jets.fixed (chartReg (uncurry height site)).2 (.of_forall fun index => (chartReg (uncurry (heights index) site)).2) gJets.values)
  have germ (field : Field ℝ) : uncurry (physical field) =ᶠ[𝓝 source]
      FoldedEndpointGraphChart.tubeChart param sectionMap ∘ FoldedSheetImplicitJets.graph (uncurry field ∘ coord) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show source ∈ Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo 0 (Real.pi/6) from inside)]
      with arg ha
    obtain ⟨unit, bound, _⟩ := sample_data tube regular buffer arg ha.1 (valid ha.2)
    exact FoldedEndpointGraphChart.graph_sample (param := param) sectionMap field arg hp unit bound
  refine ⟨composed.smooth.congr_of_eventuallyEq (germ height),
    composed.eventually_smooth.mono (fun index reg => reg.congr_of_eventuallyEq (germ (heights index))), ?_, ?_, ?_⟩
  · rw [(germ height).self_of_nhds]
    exact composed.values.congr (fun index => (germ (heights index)).self_of_nhds.symm)
  · intro vec target hv
    rw [differential, (germ height).fderiv_eq]
    exact (composed.first hv).congr fun index => DFunLike.congr_fun (germ (heights index)).fderiv_eq.symm _
  · intro left right one two hl hr
    rw [hessian, (germ height).fderiv.fderiv_eq]
    exact (composed.second hl hr).congr fun index => DFunLike.congr_fun (DFunLike.congr_fun (germ (heights index)).fderiv.fderiv_eq.symm _) _

private abbrev Data := Vec 4 × (Fin 2 → Vec 4) × (Fin 2 → Fin 2 → Vec 4)

private def dataAt (field : Field (Vec 4)) (site : ℝ × ℝ) : Data :=
  (uncurry field site, fun slot => derivAxis slot field site.1 site.2, fun row col => derivAxis row (derivAxis col field) site.1 site.2)

private def area (arg : Data) := areaNormal arg.1 (arg.2.1 0) (arg.2.1 1)
private def unitNormal (arg : Data) := direction (area arg)
private def gram (arg : Data) := Matrix.gram ℝ arg.2.1
private def form (arg : Data) := Matrix.of fun row col => ⟪arg.2.2 row col, unitNormal arg⟫_ℝ

private def traceValue (dim : ℕ) (arg : Data) := ((gram arg)⁻¹ * form arg).trace +
  (∑ slot : Fin 3, -(gap (unitNormal arg).ofLp slot / gap arg.1.ofLp slot)) + (dim - 1 : ℕ) * (-(unitNormal arg) 2 / arg.1 2)

private theorem value_cont {arg : Data} (dim : ℕ) (areaNe : area arg ≠ 0) (rank : LinearIndependent ℝ arg.2.1)
    (axial : 0 < arg.1 2) (gaps : ∀ slot, 0 < gap arg.1.ofLp slot) : ContinuousAt (traceValue dim) arg := by
  have normal : ContinuousAt unitNormal arg := (FoldedRoundSectionRegularity.direction_smooth
    (area_smooth (by fun_prop) (by fun_prop) (by fun_prop) : ContDiffAt ℝ ∞ area arg) areaNe).continuousAt
  have gramC : Continuous gram := by
    apply continuous_pi; intro row; apply continuous_pi; intro col
    change Continuous (fun pt : Data => ⟪pt.2.1 row, pt.2.1 col⟫_ℝ)
    fun_prop
  have det : (gram arg).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr rank
  have inv := (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ det)).comp (f := gram) gramC.continuousAt
  have fm : ContinuousAt form arg := by
    apply continuousAt_pi.mpr; intro row; apply continuousAt_pi.mpr; intro col
    exact (show ContinuousAt (fun pt : Data => pt.2.2 row col) arg by fun_prop).inner normal
  have gapC (slot : Fin 3) : Continuous (fun pt : Vec 4 => gap pt.ofLp slot) := by
    fin_cases slot <;> simp only [gap, Algebra.algebraMap_self_apply] <;> fun_prop
  apply ContinuousAt.add (ContinuousAt.add _ _) _
  · exact (continuous_id.matrix_trace.continuousAt.comp (f := fun pt => (gram pt)⁻¹ * form pt) (inv.mul fm))
  · have each (slot : Fin 3) : ContinuousAt (fun pt : Data => -(gap (unitNormal pt).ofLp slot / gap pt.1.ofLp slot)) arg :=
      (((gapC slot).continuousAt.comp normal).div ((gapC slot).continuousAt.comp continuousAt_fst) (gaps slot).ne').neg
    simpa only [Fin.sum_univ_three, Pi.add_def] using ((each 0).add (each 1)).add (each 2)
  · exact continuousAt_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt.comp normal).neg.div
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt.comp continuousAt_fst) axial.ne')

theorem trace_limit {fields : ℕ → Field (Vec 4)} {field : Field (Vec 4)} {site : ℝ × ℝ} (dim : ℕ)
    (jets : Jets (fun index => uncurry (fields index)) (uncurry field) (fun _ => site) site)
    (rank : LinearIndependent ℝ (fun slot => derivAxis slot field site.1 site.2))
    (normalUnit : ‖compactNormal field site.1 site.2‖ = 1) (axial : 0 < uncurry field site 2)
    (gaps : ∀ slot, 0 < gap (uncurry field site).ofLp slot) :
    Tendsto (fun index => (physicalGeometry dim (fields index) site.1 site.2).trace) atTop (𝓝 (physicalGeometry dim field site.1 site.2).trace) := by
  have velocities : Tendsto (fun index => (dataAt (fields index) site).2.1) atTop (𝓝 (dataAt field site).2.1) :=
    tendsto_pi_nhds.mpr (coordinate_first jets)
  have bends : Tendsto (fun index => (dataAt (fields index) site).2.2) atTop (𝓝 (dataAt field site).2.2) :=
    tendsto_pi_nhds.mpr fun row => tendsto_pi_nhds.mpr fun col => coordinate_second jets row col
  have inputs : Tendsto (fun index => dataAt (fields index) site) atTop (𝓝 (dataAt field site)) :=
    jets.values.prodMk_nhds (velocities.prodMk_nhds bends)
  have nz : area (dataAt field site) ≠ 0 := by
    intro hz
    change ‖direction (area (dataAt field site))‖ = 1 at normalUnit
    simp [hz, direction] at normalUnit
  change Tendsto (fun index => traceValue dim (dataAt (fields index) site)) atTop (𝓝 (traceValue dim (dataAt field site)))
  exact (value_cont (arg := dataAt field site) dim nz rank axial gaps).tendsto.comp inputs

end Cartan.FoldedGatePhysicalJetLimit
