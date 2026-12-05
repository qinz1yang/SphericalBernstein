import Cartan.Lib.FoldedAreaJetVariations

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedEnergyTestRealization

open Folded SharpContinuation FoldedEnergyTesting FoldedCenterPreparation FoldedEnergyJetSpace
open FoldedContactWeakVariation FoldedAreaJetVariations FoldedGatedEnergyIntegrability FoldedPrescribedVolumePairing

structure Prepared (moving : MovingData) (param : ℝ) (rows : BandRows) : Prop where
  positive : 0 < param
  tube : BufferedTube moving param
  caps : SmoothCapRows (fittedRows moving param) rows
  buffer : SectionBuffer (roundSection moving rows)

variable {moving : MovingData} {param : ℝ} {rows : BandRows} (chart : Prepared moving param rows)

abbrev sectionMap (moving : MovingData) (rows : BandRows) := roundSection moving rows
abbrev lagrangian (moving : MovingData) (param : ℝ) (rows : BandRows) := uncurry (density (sectionSlice (roundSection moving rows)) param)

include chart

theorem Prepared.frame : Frame param (roundSection moving rows) := preparedFrame chart.positive chart.tube chart.caps chart.buffer

theorem Prepared.joint {site : Site} (inside : site ∈ chamber) {jet : Jet} (short : |jet.1| ≤ 1 / 2 ^ 18) :
    ContDiffAt ℝ ∞ (lagrangian moving param rows) (site,jet) :=
  FoldedPreparedContactCalculus.prepared_joint chart.positive chart.tube chart.caps chart.buffer inside short

theorem Prepared.testMem (test : chamberTests) : MemLp (encoded param (roundSection moving rows) (testField test)) 2 stripMeasure :=
  encoded_memLp chart.frame (test_smooth test) (test_integrable chart.positive.le chart.tube (fun band => (chart.caps band).1) chart.buffer test)

theorem Prepared.heightMem {field : Field ℝ} (smooth : ChamberSmooth field) (gate : ClosedJet param (roundSection moving rows) field)
    (cylinder : CylinderBounds moving param) : MemLp (encoded param (roundSection moving rows) field) 2 stripMeasure :=
  encoded_memLp chart.frame smooth (gated_integrable chart.positive chart.tube cylinder chart.caps chart.buffer smooth gate)

omit chart

theorem chamber_diff {field : Field ℝ} (smooth : ChamberSmooth field) {site : Site} (inside : site ∈ chamber) :
    DifferentiableAt ℝ (uncurry field) site := ((smooth site inside).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).differentiableAt (by simp)

theorem encoded_add_ae (param : ℝ) (sectionMap : Field (Vec 4)) {first second : Field ℝ} (hf : ChamberSmooth first) (hs : ChamberSmooth second) :
    encoded param sectionMap (first + second) =ᵐ[stripMeasure] encoded param sectionMap first + encoded param sectionMap second := by
  filter_upwards [ae_interior] with site inside
  exact (congrArg (encode param sectionMap site) (jet_add (chamber_diff hf ⟨mem_univ _,inside⟩) (chamber_diff hs ⟨mem_univ _,inside⟩))).trans
    (encode_add ..)

theorem encoded_sub_ae (param : ℝ) (sectionMap : Field (Vec 4)) {first second : Field ℝ} (hf : ChamberSmooth first) (hs : ChamberSmooth second) :
    encoded param sectionMap (first - second) =ᵐ[stripMeasure] encoded param sectionMap first - encoded param sectionMap second := by
  filter_upwards [ae_interior] with site inside
  exact (congrArg (encode param sectionMap site) (jet_sub (chamber_diff hf ⟨mem_univ _,inside⟩) (chamber_diff hs ⟨mem_univ _,inside⟩))).trans
    (encode_sub ..)

def testMap (chart : Prepared moving param rows) : chamberTests →ₗ[ℝ] Hilbert where
  toFun test := (chart.testMem test).toLp _
  map_add' first second := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact encoded_add_ae param (roundSection moving rows) (test_smooth first) (test_smooth second)
  map_smul' coeff test := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun site => (congrArg (encode param (roundSection moving rows) site) (jet_smul coeff (testField test) site)).trans (encode_smul ..)

include chart

theorem norm_testMap (test : chamberTests) : ‖testMap chart test‖ = energyNorm param (roundSection moving rows) (testField test) :=
  (energyNorm_eq_norm chart.frame (chart.testMem test)).symm

theorem distance_eq {height : Field ℝ} (smooth : ChamberSmooth height) (member : MemLp (encoded param (roundSection moving rows) height) 2 stripMeasure)
    (test : chamberTests) : dist (member.toLp _) (testMap chart test) = energyNorm param (roundSection moving rows) (height - testField test) := by
  have equal := encoded_sub_ae param (roundSection moving rows) smooth (test_smooth test)
  have finite := (memLp_congr_ae equal).mpr (member.sub (chart.testMem test))
  rw [energyNorm_eq_norm chart.frame finite, finite.toLp_congr (member.sub (chart.testMem test)) equal, member.toLp_sub (chart.testMem test), dist_eq_norm]
  rfl

theorem approximants {height : Field ℝ} (smooth : ChamberSmooth height) (member : MemLp (encoded param (roundSection moving rows) height) 2 stripMeasure)
    (dense : InTestClosure param (roundSection moving rows) height) :
    ∃ seq : ℕ → chamberTests, Tendsto (fun index => testMap chart (seq index)) atTop (𝓝 (member.toLp _)) := by
  have closure : member.toLp _ ∈ closure (Set.range (testMap chart)) := by
    apply Metric.mem_closure_iff.mpr
    intro radius positive
    obtain ⟨test, small⟩ := dense radius positive
    exact ⟨_, ⟨test,rfl⟩, (distance_eq chart smooth member test).trans_lt small⟩
  obtain ⟨seq, inRange, converges⟩ := mem_closure_iff_seq_limit.mp closure
  choose tests equal using inRange
  exact ⟨tests, by simpa only [equal] using converges⟩

omit chart

theorem diagonal_to_mixed {Test Space : Type*} [AddCommGroup Test] [Module ℝ Test] [NormedAddCommGroup Space]
    [InnerProductSpace ℝ Space] (lift : Test →ₗ[ℝ] Space) (form : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ)
    (symm : ∀ left right, form left right = form right left) {budget : ℝ} (positive : 0 ≤ budget)
    (bound : ∀ test, |form test test| ≤ budget * ‖lift test‖ ^ 2) (left right : Test) :
    |form left right| ≤ budget * ‖lift left‖ * ‖lift right‖ := by
  have poly (scale : ℝ) : 0 ≤ (budget * ‖lift right‖ ^ 2) * (scale * scale) + (-2 * form left right) * scale + budget * ‖lift left‖ ^ 2 := by
    have plus := (abs_le.mp (bound (left + scale • right))).2
    have minus := (abs_le.mp (bound (left - scale • right))).1
    have paral := parallelogram_law_with_norm ℝ (lift left) (scale • lift right)
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, ← symm left right] at plus minus
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at paral
    nlinarith only [plus, minus, congrArg (fun value : ℝ => budget * value) paral]
  have disc := discrim_le_zero poly
  unfold discrim at disc
  exact abs_le_of_sq_le_sq (by nlinarith only [disc]) (by positivity)

end Cartan.FoldedEnergyTestRealization
