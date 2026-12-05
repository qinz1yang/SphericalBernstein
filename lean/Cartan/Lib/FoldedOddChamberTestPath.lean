import Cartan.Lib.FoldedChamberAreaPath
import Cartan.Lib.CylinderChamberDensity

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedOddChamberTestPath

open Folded SharpContinuation FoldedChamberAreaPath CylinderChamberDensity

theorem reflected_vanishes (test : chamberTests) {label : ℝ} (positive : 0 ≤ label) (time : ℝ) :
    test.val (time, -label) = 0 := by
  by_contra nonzero
  have inside := (test_properties test).2.2 (subset_tsupport _ (show (time,-label) ∈ support test.val from nonzero))
  linarith [inside.2.1]

theorem positive_value (height : Field ℝ) (test : chamberTests) (amp time : ℝ) {label : ℝ}
    (positive : 0 ≤ label) : oddLine height test amp time label = height time label + amp * test.val (time,label) := by
  simp [oddLine, reflected_vanishes test positive]

theorem odd {height : Field ℝ} (signed : ∀ time label, label ∈ labels → height time (-label) = -height time label)
    (test : chamberTests) (amp time label : ℝ) (valid : label ∈ labels) :
    oddLine height test amp time (-label) = -oddLine height test amp time label := by
  simp only [oddLine, signed time label valid, neg_neg]; ring

theorem perturbation_smooth (test : chamberTests) (amp : ℝ) :
    ContDiff ℝ ∞ (fun site : ℝ × ℝ => amp * (test.val site - test.val (site.1,-site.2))) := by
  have smooth := (test_properties test).1
  exact contDiff_const.mul (smooth.sub (smooth.comp (contDiff_fst.prodMk contDiff_snd.neg)))

theorem continuous_path {height : Field ℝ} (continuous : ContinuousOn (uncurry height) (univ ×ˢ labels))
    (test : chamberTests) (amp : ℝ) : ContinuousOn (uncurry (oddLine height test amp)) (univ ×ˢ labels) :=
  continuous.add (perturbation_smooth test amp).continuous.continuousOn

theorem smooth_path {height : Field ℝ} (smooth : ChamberSmooth height) (test : chamberTests) (amp : ℝ) :
    ChamberSmooth (oddLine height test amp) :=
  smooth.add (perturbation_smooth test amp).contDiffOn

theorem eventually_small {height : Field ℝ} (bound : ∀ time label, label ∈ labels → |height time label| ≤ 1 / 2 ^ 23)
    (test : chamberTests) : ∀ᶠ amp : ℝ in 𝓝 0, ∀ time label, label ∈ labels →
      |oddLine height test amp time label| ≤ 1 / 2 ^ 18 := by
  obtain ⟨cap, nonneg, estimate⟩ := (test_properties test).2.1.exists_bound_iteratedFDeriv (test_properties test).1 0
  have bounded (site : ℝ × ℝ) : |test.val site| ≤ cap := by simpa using estimate 0 le_rfl site
  have near : ∀ᶠ amp : ℝ in 𝓝 0, |amp| * (2*cap) < 1/2^18 - 1/2^23 := by
    apply ContinuousAt.eventually_lt (f := fun amp : ℝ => |amp| * (2*cap)) (g := fun _ => _)
      (continuous_abs.continuousAt.mul continuousAt_const) continuousAt_const
    norm_num
  filter_upwards [near] with amp small time label valid
  unfold oddLine
  calc |height time label + amp * (test.val (time,label) - test.val (time,-label))| ≤
        |height time label| + |amp| * |test.val (time,label) - test.val (time,-label)| := by rw [← abs_mul]; apply abs_add_le
    _ ≤ 1 / 2 ^ 23 + |amp| * (2*cap) := by
      gcongr
      · exact bound time label valid
      · linarith [abs_sub (test.val (time,label)) (test.val (time,-label)), bounded (time,label), bounded (time,-label)]
    _ ≤ _ := by linarith

theorem positive_axis {height : Field ℝ} (smooth : ChamberSmooth height) (test : chamberTests) (amp : ℝ)
    {site : ℝ × ℝ} (inside : site ∈ strip) (index : Fin 2) :
    derivAxis index (oddLine height test amp) site.1 site.2 =
      derivAxis index height site.1 site.2 + amp * derivAxis index (testField test) site.1 site.2 := by
  have germ : uncurry (oddLine height test amp) =ᶠ[𝓝 site] (fun arg => uncurry height arg + amp * test.val arg) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds inside] with arg member using positive_value height test amp arg.1 member.2.1.le
  have heightDiff := (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)).differentiableAt (by simp)
  have xline := (continuous_id.prodMk (continuous_const (y := site.2))).tendsto site.1
  have zline := ((continuous_const (y := site.1)).prodMk continuous_id).tendsto site.2
  fin_cases index
  · change deriv (fun time => oddLine height test amp time site.2) site.1 = _
    refine (germ.comp_tendsto xline).deriv_eq.trans ?_
    have hdx : DifferentiableAt ℝ (fun time => height time site.2) site.1 :=
      heightDiff.comp (f := fun time => (time,site.2)) site.1 (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (hdx.hasDerivAt.add
      (((radial_hasDerivAt test site.1 site.2).differentiableAt.hasDerivAt).const_mul amp)).deriv
  · change deriv (oddLine height test amp site.1) site.2 = _
    refine (germ.comp_tendsto zline).deriv_eq.trans ?_
    have hdz : DifferentiableAt ℝ (height site.1) site.2 :=
      heightDiff.comp (f := fun label => (site.1,label)) site.2 ((differentiableAt_const _).prodMk differentiableAt_id)
    exact (hdz.hasDerivAt.add
      (((angular_hasDerivAt test site.1 site.2).differentiableAt.hasDerivAt).const_mul amp)).deriv

theorem density_off_support (param : ℝ) (sectionMap : Field (Vec 4)) (height : Field ℝ)
    (test : chamberTests) (amp : ℝ) {site : ℝ × ℝ} (outside : site ∉ tsupport test.val) :
    lineDensity param sectionMap height test amp site = lineDensity param sectionMap height test 0 site := by
  have germ := notMem_tsupport_iff_eventuallyEq.mp outside
  have first := germ.comp_tendsto ((continuous_id.prodMk (continuous_const (y := site.2))).tendsto site.1)
  have second := germ.comp_tendsto (((continuous_const (y := site.1)).prodMk continuous_id).tendsto site.2)
  have zero : test.val site = 0 := germ.self_of_nhds
  have dx : derivAxis 0 (testField test) site.1 site.2 = 0 := first.deriv_eq.trans (deriv_const ..)
  have dz : derivAxis 1 (testField test) site.1 site.2 = 0 := second.deriv_eq.trans (deriv_const ..)
  simp [lineDensity, dx, dz, testField, zero]

end Cartan.FoldedOddChamberTestPath
