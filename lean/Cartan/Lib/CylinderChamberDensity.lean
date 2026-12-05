import Cartan.Lib.CylinderTailWeight
import Cartan.Lib.CylinderTailSquare

noncomputable section

open Set MeasureTheory Real
open scoped ContDiff Topology

namespace Cartan.CylinderChamberDensity

abbrev strip := (univ : Set ℝ) ×ˢ Ioo 0 (π / 6)

theorem test_properties (test : Folded.chamberTests) : ContDiff ℝ ∞ test.val ∧
    HasCompactSupport test.val ∧ tsupport test.val ⊆ strip := by
  rcases test with ⟨height, membership⟩
  change ContDiff ℝ ∞ height ∧ HasCompactSupport height ∧ tsupport height ⊆ strip
  induction membership using Submodule.span_induction with
  | mem height member => exact member
  | zero => exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  | add left right _ _ hl hr =>
    exact ⟨hl.1.add hr.1, hl.2.1.add hr.2.1, (tsupport_add ..).trans (union_subset hl.2.2 hr.2.2)⟩
  | smul scale height _ ih =>
    exact ⟨contDiff_const.smul ih.1, ih.2.1.smul_left (f := fun _ => scale),
      (tsupport_smul_subset_right (fun _ => scale) height).trans ih.2.2⟩

def radialD (height : ℝ × ℝ → ℝ) (point : ℝ × ℝ) := (fderiv ℝ height point) (1,0)
def angularD (height : ℝ × ℝ → ℝ) (point : ℝ × ℝ) := (fderiv ℝ height point) (0,1)

theorem radial_hasDerivAt (test : Folded.chamberTests) (x z : ℝ) :
    HasDerivAt (fun t => test.val (t,z)) (radialD test.val (x,z)) x :=
  (((test_properties test).1.differentiable (by simp) (x,z)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x z))

theorem angular_hasDerivAt (test : Folded.chamberTests) (x z : ℝ) :
    HasDerivAt (fun t => test.val (x,t)) (angularD test.val (x,z)) z :=
  (((test_properties test).1.differentiable (by simp) (x,z)).hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))

theorem radial_continuous (test : Folded.chamberTests) : Continuous (radialD test.val) :=
  ((test_properties test).1.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

theorem angular_continuous (test : Folded.chamberTests) : Continuous (angularD test.val) :=
  ((test_properties test).1.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

def density (moving : MovingData) (param shift : ℝ) (test : Folded.chamberTests) (point : ℝ × ℝ) :=
  MovingWindowForms.radialMass param point.1 * cos (3 * point.2) *
    (shiftedForm moving param shift point.1 point.2).eval
      ![timeRate param point.1 * radialD test.val point, angularD test.val point] (test.val point)

theorem density_zero {moving : MovingData} {param shift : ℝ} {test : Folded.chamberTests} {point : ℝ × ℝ}
    (outside : point ∉ tsupport test.val) : density moving param shift test point = 0 := by
  simp [density, CylinderTailSquare.eval_pair, radialD, angularD, fderiv_of_notMem_tsupport ℝ outside,
    image_eq_zero_of_notMem_tsupport outside]

private theorem variable_eval {space : Type*} [TopologicalSpace space] {domain : Set space}
    (form : space → Form) (fixed : ∀ velocity value, ContinuousOn (fun p => (form p).eval velocity value) domain)
    {radial angular height : space → ℝ} (hr : ContinuousOn radial domain) (ha : ContinuousOn angular domain)
    (hh : ContinuousOn height domain) : ContinuousOn (fun p => (form p).eval ![radial p, angular p] (height p)) domain := by
  let sample := fun r a h : ℝ => fun p => (form p).eval ![r,a] h
  have cont (r a h : ℝ) : ContinuousOn (sample r a h) domain := fixed _ _
  have interp (p : space) : (form p).eval ![radial p,angular p] (height p) =
      sample 1 0 0 p * radial p ^ 2 + sample 0 1 0 p * angular p ^ 2 + sample 0 0 1 p * height p ^ 2 +
      (sample 1 1 0 p - sample 1 0 0 p - sample 0 1 0 p) * radial p * angular p +
      (sample 1 0 1 p - sample 1 0 0 p - sample 0 0 1 p) * radial p * height p +
      (sample 0 1 1 p - sample 0 1 0 p - sample 0 0 1 p) * angular p * height p := by
    simp [sample, CylinderTailSquare.eval_pair]; ring
  simp_rw [interp]; fun_prop

theorem density_continuous {moving : MovingData} {param shift : ℝ} (hp : 0 ≤ param)
    (control : MovingWindowForms.coefficientControl moving param shift) (test : Folded.chamberTests) :
    Continuous (density moving param shift test) := by
  have hform := variable_eval (fun p : ℝ × ℝ => shiftedForm moving param shift p.1 p.2) control.1
    (((CylinderTailWeight.rate_continuous param).comp continuous_fst).mul (radial_continuous test)).continuousOn
    (angular_continuous test).continuousOn (test_properties test).1.continuous.continuousOn
  have interior : ContinuousOn (density moving param shift test) strip :=
    ((((CylinderTailWeight.mass_continuous hp).comp continuous_fst).mul
      (continuous_cos.comp (continuous_const.mul continuous_snd))).continuousOn).mul hform
  apply continuous_iff_continuousAt.mpr
  intro point
  by_cases inside : point ∈ strip
  · exact interior.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)
  · have outside : point ∉ tsupport test.val := fun h => inside ((test_properties test).2.2 h)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [((isClosed_tsupport test.val).isOpen_compl.mem_nhds outside)] with p hp'
    exact density_zero hp'

theorem slice_eq (moving : MovingData) (param shift : ℝ) (test : Folded.chamberTests) (x : ℝ) :
    MovingWindowForms.sliceValue moving param shift test.val x = ∫ z in (0 : ℝ)..(π/6), density moving param shift test (x,z) := by
  unfold MovingWindowForms.sliceValue; dsimp only
  apply intervalIntegral.integral_congr; intro z hz
  simp [density, derivAxis, (radial_hasDerivAt test x z).deriv, (angular_hasDerivAt test x z).deriv]

theorem normalization (moving : MovingData) (param shift : ℝ) (test : Folded.chamberTests) :
    Folded.shiftedIntegral moving param shift test / 3 =
      ∫ x : ℝ, MovingWindowForms.sliceValue moving param shift test.val x := by
  unfold Folded.shiftedIntegral MovingWindowForms.sliceValue MovingWindowForms.radialMass
  dsimp only
  apply (div_eq_iff (by norm_num : (3:ℝ) ≠ 0)).mpr
  rw [mul_comm, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae; filter_upwards with x
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro z hz; ring

end Cartan.CylinderChamberDensity
