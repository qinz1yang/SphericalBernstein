import Cartan.Lib.ChamberTrialClipEnergy
import Cartan.Lib.PhysicalTrialRadialProfiles
import Cartan.Lib.PhysicalTrialQuadrature

noncomputable section

open Real Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Cartan.PhysicalTrialCoreFunctions

open ChamberTrialCutoff ChamberTrialClipEnergy PhysicalTrialRadialProfiles PhysicalTrialQuadrature
open PhysicalChamberForms

def wave (label : ℝ) := sin (3 * label)

theorem wave_smooth : ContDiff ℝ ∞ wave := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem wave_deriv (label : ℝ) : deriv wave label = cos (3 * label) * 3 := by
  unfold wave
  simpa only [id_eq, mul_one] using (((hasDerivAt_id label).const_mul 3).sin).deriv

def radial (scale : ℝ) (row : Fin 17 → ℝ) (index : ℕ) := clip radialEnd index (approx scale row index)

def angular (index : ℕ) := clip angleEnd index wave

def testSeq (scale : ℝ) (row : Fin 17 → ℝ) (index : ℕ) (point : ℝ × ℝ) :=
  radial scale row index point.1 * angular index point.2

def target (scale : ℝ) (row : Fin 17 → ℝ) (point : ℝ × ℝ) := wave point.2 * profile scale row point.1

theorem physical_eq (dim : ℕ) (center : PhysicalCenter) (slot : Fin 2) (beta label : ℝ) :
    physicalTrial dim center slot beta label = target center.baseStretch (trialSamples dim slot) (beta, label) := rfl

theorem testSeq_smooth {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) (index : ℕ) :
    ContDiff ℝ ∞ (testSeq scale row index) :=
  ((clip_smooth (approx_smooth hs row index) radialEnd index).comp contDiff_fst).mul
    ((clip_smooth wave_smooth angleEnd index).comp contDiff_snd)

theorem testSeq_mem {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) (index : ℕ) :
    testSeq scale row index ∈ tests := by
  let gap := exp (-2 * width index)
  let rect := Icc gap (radialEnd - gap) ×ˢ Icc gap (angleEnd - gap)
  have hcompact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hsup : Function.support (testSeq scale row index) ⊆ rect := by
    intro point hp
    have hne : radial scale row index point.1 * angular index point.2 ≠ 0 := hp
    obtain ⟨hfirst, hsecond⟩ := mul_ne_zero_iff.mp hne
    exact ⟨clip_support _ radialEnd index hfirst, clip_support _ angleEnd index hsecond⟩
  have hgap : 0 < gap := exp_pos _
  refine Submodule.subset_span ⟨testSeq_smooth hs row index, HasCompactSupport.of_support_subset_isCompact hcompact hsup, ?_⟩
  apply (closure_minimal hsup hcompact.isClosed).trans
  intro point hp
  exact ⟨⟨hgap.trans_le hp.1.1, hp.1.2.trans_lt (sub_lt_self _ hgap)⟩,
    ⟨hgap.trans_le hp.2.1, hp.2.2.trans_lt (sub_lt_self _ hgap)⟩⟩

theorem testSeq_eventually {scale : ℝ} (hs : 0 < scale) (row : Fin 17 → ℝ) :
    ∀ᵐ point ∂rectangle, ∀ᶠ index : ℕ in atTop,
      testSeq scale row index =ᶠ[𝓝 point] target scale row := by
  have hr := (Measure.quasiMeasurePreserving_fst (μ := segment radialEnd) (ν := segment angleEnd)).ae
    (approx_eventually hs row)
  filter_upwards [hr, ae_interior] with point he hin
  filter_upwards [he, clip_eventually hin.1 (approx scale row), clip_eventually hin.2 (fun _ => wave)]
    with index heq hrad hang
  have hr' : radial scale row index =ᶠ[𝓝 point.1] profile scale row := hrad.trans heq
  have ha' : angular index =ᶠ[𝓝 point.2] wave := hang
  filter_upwards [continuousAt_fst.eventually hr', continuousAt_snd.eventually ha'] with arg hx hy
  change radial scale row index arg.1 * angular index arg.2 = wave arg.2 * profile scale row arg.1
  rw [hx, hy, mul_comm]

theorem equal_jet {first second : ℝ × ℝ → ℝ} {point : ℝ × ℝ} (heq : first =ᶠ[𝓝 point] second) :
    jet first point = jet second point := by
  ext axis
  unfold jet derivAxis
  split_ifs
  · have h : ContinuousAt (fun arg : ℝ => (arg, point.2)) point.1 := by fun_prop
    apply Filter.EventuallyEq.deriv_eq
    exact h.eventually heq
  · have h : ContinuousAt (fun arg : ℝ => (point.1, arg)) point.2 := by fun_prop
    apply Filter.EventuallyEq.deriv_eq
    exact h.eventually heq

theorem pair_eventually {dim : ℕ} (center : PhysicalCenter) (coeff offset : ℝ) {scale : ℝ}
    (hs : 0 < scale) (first second : Fin 17 → ℝ) : ∀ᵐ point ∂rectangle, ∀ᶠ index : ℕ in atTop,
    pair dim center coeff offset (testSeq scale first index) (testSeq scale second index) point =
      pair dim center coeff offset (target scale first) (target scale second) point := by
  filter_upwards [testSeq_eventually hs first, testSeq_eventually hs second] with point hfirst hsecond
  filter_upwards [hfirst, hsecond] with index hf hh
  simp only [pair, equal_jet hf, equal_jet hh, hf.eq_of_nhds, hh.eq_of_nhds]

end Cartan.PhysicalTrialCoreFunctions
