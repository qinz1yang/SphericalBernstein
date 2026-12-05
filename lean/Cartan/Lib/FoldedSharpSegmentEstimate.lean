import Cartan.Lib.FoldedMixedTestContinuity
import Cartan.Lib.FoldedAreaSegmentRate
import Cartan.Lib.FoldedPrescribedEnergyTests
import Cartan.Spec.folded_area_segment_test_remainder

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cartan.FoldedSharpSegmentEstimate

open Folded SharpContinuation FoldedEnergyTesting FoldedAreaSegmentRate FoldedEnergyTestRealization FoldedMixedTestForms
open FoldedAreaJetVariations FoldedEnergyJetSpace FoldedMixedTestContinuity FoldedContactWeakVariation

theorem prepared_remainder {moving : MovingData} {param : ℝ} {rows : BandRows} (chart : Prepared moving param rows)
    (cylinder : CylinderBounds moving param) (hessian : HessianBounds param (roundSection moving rows)) {height : Field ℝ}
    (smooth : ChamberSmooth height) (gate : ClosedJet param (roundSection moving rows) height)
    (dense : InTestClosure param (roundSection moving rows) height) (test : chamberTests) (unit : UnitTest param (roundSection moving rows) test) :
    |firstVariation param (roundSection moving rows) height test - firstVariation param (roundSection moving rows) 0 test -
      centerPairing param (roundSection moving rows) height test| ≤ budget / 2 * energyNorm param (roundSection moving rows) height := by
  let sectionMap := roundSection moving rows
  let path := fun scale : ℝ => firstVariation param sectionMap (scale • height) test
  let rate := fun scale : ℝ => mixed param sectionMap (scale • height) height (testField test)
  have diff (scale : ℝ) (inside : scale ∈ Icc (0 : ℝ) 1) : HasDerivAt path (rate scale) scale :=
    firstVariation_hasDerivAt chart smooth gate test inside
  have member := chart.heightMem smooth gate cylinder
  obtain ⟨seq,limit⟩ := approximants chart smooth member dense
  have reg {scale : ℝ} (inside : scale ∈ Icc (0 : ℝ) 1) : RegularBase param sectionMap (scale • height) :=
    ⟨scaled_smooth smooth scale, fun _ hm => scaled_joint chart gate ⟨by linarith [inside.1],by linarith [inside.2]⟩ hm⟩
  have regZero : RegularBase param sectionMap 0 := by simpa only [zero_smul] using reg (scale := 0) ⟨le_rfl,zero_le_one⟩
  have mixedBound (scale : ℝ) (inside : scale ∈ Icc (0 : ℝ) 1) : |rate scale - rate 0| ≤ scale * (budget * energyNorm param sectionMap height) := by
    have loss : 0 ≤ scale * budget := mul_nonneg inside.1 (by norm_num [budget])
    have diagonal := hessian.change height smooth gate scale inside
    have upper (index : ℕ) := change_bound chart (reg inside) regZero loss diagonal (seq index) test
    have first := mixed_tendsto chart (reg inside) test smooth member limit
    have second := mixed_tendsto chart regZero test smooth member limit
    have rhs := ((tendsto_const_nhds (x := scale * budget)).mul limit.norm).mul (tendsto_const_nhds (x := ‖testMap chart test‖))
    have passage := le_of_tendsto_of_tendsto (first.sub second).abs rhs (Eventually.of_forall upper)
    have tnorm : ‖testMap chart test‖ ≤ 1 := (norm_testMap chart test).trans_le unit
    have hnorm := energyNorm_eq_norm chart.frame member
    simp only [rate, zero_smul]
    calc
      _ ≤ scale * budget * ‖member.toLp _‖ * ‖testMap chart test‖ := passage
      _ ≤ scale * budget * ‖member.toLp _‖ := mul_le_of_le_one_right (mul_nonneg loss (norm_nonneg _)) tnorm
      _ = _ := by rw [← hnorm, mul_assoc]
  have result := half_segment_bound diff mixedBound
  change |path 1 - path 0 - rate 0| ≤ (budget * energyNorm param sectionMap height) / 2 at result
  rw [center_eq_mixed chart smooth gate]
  simp only [path, rate, one_smul, zero_smul] at result
  exact result.trans_eq (by ring)

theorem fine_area_segment_remainder : Spec.folded_area_segment_test_remainder := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff, positive, stable⟩ := FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube
  refine ⟨cutoff,positive,?_⟩
  intro rows force ready sectionMap hessian height smooth gate dense test unit
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have chart : Prepared moving param rows := ⟨div_pos (by norm_num) (by linarith), tube,
    fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩,stable rows force ready⟩
  exact prepared_remainder chart cylinder hessian smooth gate dense test unit

end Cartan.FoldedSharpSegmentEstimate
