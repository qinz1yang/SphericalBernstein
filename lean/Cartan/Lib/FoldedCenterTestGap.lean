import Cartan.Lib.FoldedCenterFormContinuity
import Cartan.Lib.FoldedFiniteTestGap
import Cartan.Spec.folded_center_hessian_test_gap

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace Cartan.FoldedCenterTestGap

open Folded SharpContinuation FoldedEnergyTesting FoldedAreaSegmentRate FoldedEnergyTestRealization FoldedMixedTestForms
open FoldedAreaJetVariations FoldedEnergyJetSpace FoldedMixedTestContinuity FoldedContactWeakVariation
open FoldedPrescribedVolumePairing FoldedGatedEnergyIntegrability

theorem injective_testMap {moving : MovingData} {param : ℝ} {rows : BandRows} (chart : Prepared moving param rows) :
    Injective (testMap chart) := by
  intro first second equal
  have same := ((chart.testMem first).toLp_eq_toLp_iff (chart.testMem second)).mp equal
  have ae : first.val =ᵐ[stripMeasure] second.val := by
    filter_upwards [same, ae_interior] with site agree inside
    have member : site ∈ chamber := ⟨mem_univ _,inside⟩
    have jets := congrArg (decode param (roundSection moving rows) site) agree
    simp only [encoded, decode_encode chart.frame member] at jets
    exact congrArg Prod.fst jets
  rw [FoldedGatedEnergyIntegrability.stripMeasure_eq] at ae
  have fs := CylinderChamberDensity.test_properties first
  have ss := CylinderChamberDensity.test_properties second
  have agreeOn := Measure.eqOn_open_of_ae_eq ae (isOpen_univ.prod isOpen_Ioo) fs.1.continuous.continuousOn ss.1.continuous.continuousOn
  apply Subtype.ext
  funext site
  by_cases interior : site ∈ chamber
  · exact agreeOn interior
  · rw [image_eq_zero_of_notMem_tsupport (fun h => interior (fs.2.2 h)),image_eq_zero_of_notMem_tsupport (fun h => interior (ss.2.2 h))]

private theorem gap_limit {Test Energy : Type} [AddCommGroup Test] [Module ℝ Test] [NormedAddCommGroup Energy]
    [InnerProductSpace ℝ Energy] (lift : Test →ₗ[ℝ] Energy) (injective : Injective lift)
    (form : LinearMap.BilinForm ℝ Test) (symmetry : ∀ first second, form first second = form second first)
    {constant gap : ℝ} (positive : 0 < gap) (nonneg : 0 ≤ constant) {count : ℕ}
    (brackets : Spectral.BracketsIndex count (fun test => form test test - gap * ‖lift test‖ ^ 2) (fun test => form test test + gap * ‖lift test‖ ^ 2))
    (bounded : ∀ first second, |form first second| ≤ constant * ‖lift first‖ * ‖lift second‖)
    {height : Energy} {seq : ℕ → Test} (converges : Tendsto (fun index => lift (seq index)) atTop (𝓝 height))
    {weak : Test → ℝ} (pairing : ∀ test, Tendsto (fun index => form (seq index) test) atTop (𝓝 (weak test)))
    {bound : ℝ} (boundTests : ∀ test, ‖lift test‖ ≤ 1 → |weak test| ≤ bound) : gap * ‖height‖ ≤ bound := by
  have eqErr (index : ℕ) (test : Test) : |form (seq index) test - weak test| ≤ constant * dist (lift (seq index)) height * ‖lift test‖ := by
    have est (other : ℕ) := bounded (seq index - seq other) test
    simp only [map_sub, LinearMap.sub_apply, ← dist_eq_norm] at est
    exact le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := form (seq index) test)).sub (pairing test)).abs)
      (((tendsto_const_nhds (x := constant)).mul ((tendsto_const_nhds (x := lift (seq index))).dist converges)).mul
        (tendsto_const_nhds (x := ‖lift test‖))) (Eventually.of_forall est)
  have testBound (index : ℕ) : gap * ‖lift (seq index)‖ ≤ bound + constant * dist (lift (seq index)) height := by
    obtain ⟨test,small,detect⟩ := FoldedFiniteTestGap.mapped_test_witness lift injective form symmetry positive brackets (seq index)
    have err := (eqErr index test).trans (mul_le_of_le_one_right (mul_nonneg nonneg dist_nonneg) small)
    have triangle := abs_add_le (form (seq index) test - weak test) (weak test)
    rw [sub_add_cancel] at triangle
    exact detect.trans (by linarith only [triangle,err,boundTests test small])
  have rhs := (tendsto_const_nhds (x := bound)).add ((tendsto_const_nhds (x := constant)).mul (tendsto_iff_dist_tendsto_zero.mp converges))
  simpa only [mul_zero, add_zero] using le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := gap)).mul converges.norm) rhs (Eventually.of_forall testBound)

theorem fine_center_gap : Spec.folded_center_hessian_test_gap := by
  intro moving dim dimension param tube cylinder
  obtain ⟨cutoff, positive, stable⟩ := (FoldedPrescribedEnergyTests.fine_sectionBuffer moving dim dimension tube).and
    (FoldedCenterFormContinuity.fine_center_bound moving dim dimension tube cylinder)
  refine ⟨cutoff, positive, ?_⟩
  intro rows force ready sectionMap hessian height smooth gate dense bound boundPos boundTests
  obtain ⟨buffer, diagonal⟩ := stable rows force ready
  have dimGe : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have chart : Prepared moving param rows := ⟨div_pos (by norm_num) (by linarith), tube,
    fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩,buffer⟩
  have regZero : RegularBase param sectionMap 0 := ⟨contDiffOn_const, fun _ inside => chart.joint inside (by simp [jetAt])⟩
  let form := FoldedMixedTestForms.form regZero
  let lift := testMap chart
  have matchH (test : chamberTests) : areaHessian param sectionMap 0 test = form test test := hessian_eq_mixed regZero.smooth regZero.joint test
  have matchE (test : chamberTests) : energySq param sectionMap (testField test) = ‖lift test‖ ^ 2 := by
    rw [show ‖lift test‖ = energyNorm param sectionMap (testField test) from norm_testMap chart test, energyNorm,
      Real.sq_sqrt (FoldedBufferedEnergyMass.energySq_nonneg buffer chart.positive.le _)]
  have center := hessian.center
  simp_rw [matchH,matchE] at center
  have symmetry (left right : chamberTests) : form left right = form right left := mixed_comm regZero _ _
  have controlled := diagonal_to_mixed lift form symmetry (by norm_num : 0 ≤ (1000 : ℝ))
    (fun test => by rw [← matchH, ← matchE]; exact diagonal test)
  have member := chart.heightMem smooth gate cylinder
  obtain ⟨seq, limit⟩ := approximants chart smooth member dense
  have estimate := gap_limit lift (injective_testMap chart) form symmetry (by norm_num : (0:ℝ) < 255/65536)
    (by norm_num) center controlled limit (fun test => mixed_tendsto chart regZero test smooth member limit)
    (bound := bound) (fun test small => by
      have size : UnitTest param sectionMap test := (norm_testMap chart test).symm.trans_le small
      rw [← center_eq_mixed chart smooth gate]; exact boundTests test size)
  exact (congrArg ((255 / 65536 : ℝ) * ·) (energyNorm_eq_norm chart.frame member)).le.trans estimate

end Cartan.FoldedCenterTestGap
