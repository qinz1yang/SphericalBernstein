import Cartan.Proof.cartan_binding_polar_curvature_extension.Calculus
import Cartan.Lib.SmoothIntegralWallDivision

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Cartan.Proof.BindingPolarCurvature

open FoldedBindingCollar

def wallPath (pair : ℝ × ℝ) (time : ℝ) : ℝ := wall + time * (pair.2 - wall)

theorem wallPath_mem {radial label time : ℝ} (hz : label ∈ Icc 0 wall)
    (ht : time ∈ Icc 0 1) : wallPath (radial, label) time ∈ Icc 0 wall := by
  change 0 ≤ wall + time * (label - wall) ∧ wall + time * (label - wall) ≤ wall
  constructor
  · nlinarith [hz.1, mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hz.2)]
  · linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr hz.2)]

def wallIntegrand (field : ℝ × ℝ → ℝ) (arg : (ℝ × ℝ) × ℝ) : ℝ :=
  labelJet field (arg.1.1, wallPath arg.1 arg.2)

def dividedGap (field : ℝ × ℝ → ℝ) (pair : ℝ × ℝ) : ℝ :=
  ∫ time in Icc (0 : ℝ) 1, wallIntegrand field (pair, time)

theorem integrand_smooth {width radial label time : ℝ} {field : ℝ × ℝ → ℝ}
    (smooth : SmoothStrip width field) (hr : radial ∈ Icc 0 width)
    (hz : label ∈ Icc 0 wall) (ht : time ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (wallIntegrand field) ((radial, label), time) := by
  have path : ContDiff ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => (arg.1.1, wallPath arg.1 arg.2)) := by
    dsimp [wallPath]
    fun_prop
  exact (labelJet_smooth smooth radial hr _ (wallPath_mem (radial := radial) hz ht)).comp
    ((radial, label), time) path.contDiffAt

theorem dividedGap_smooth {width : ℝ} {field : ℝ × ℝ → ℝ} (smooth : SmoothStrip width field) :
    SmoothStrip width (dividedGap field) := by
  intro radial hr label hz
  apply contDiffAt_infty.mpr
  intro order
  let regular := {arg | ContDiffAt ℝ order (wallIntegrand field) arg}
  have hopen : IsOpen regular := isOpen_iff_mem_nhds.mpr fun arg h =>
    (show ContDiffAt ℝ order (wallIntegrand field) arg from h).eventually (by simp)
  have included : ({(radial, label)} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ regular := by
    rintro ⟨pair, time⟩ ⟨rfl, ht⟩
    exact contDiffAt_infty.mp (integrand_smooth smooth hr hz ht) order
  obtain ⟨patch, times, hp, _, hpair, ht, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen included
  have intSmooth := Polar.contDiffOn_integral_of_isCompact (order : ℕ∞) isCompact_Icc volume
    hp hopen (Set.Subset.trans (Set.prod_mono_right ht) hprod)
    (show ContDiffOn ℝ order (wallIntegrand field) regular from fun arg h =>
      (show ContDiffAt ℝ order (wallIntegrand field) arg from h).contDiffWithinAt)
  exact intSmooth.contDiffAt (hp.mem_nhds (singleton_subset_iff.mp hpair))

theorem dividedGap_factor {width radial label : ℝ} {field : ℝ × ℝ → ℝ}
    (smooth : SmoothStrip width field) (hr : radial ∈ Icc 0 width)
    (hz : label ∈ Icc 0 wall) (vanish : field (radial, wall) = 0) :
    field (radial, label) = (label - wall) * dividedGap field (radial, label) := by
  let pair := (radial, label)
  have hline (time : ℝ) (ht : time ∈ Icc 0 1) :
      HasDerivAt (fun time => field (radial, wallPath pair time))
        ((label - wall) * wallIntegrand field (pair, time)) time := by
    have pathDiff : HasDerivAt (wallPath pair) (label - wall) time := by
      change HasDerivAt (fun arg : ℝ => wall + arg * (label - wall)) _ _
      simpa only [id, one_mul] using (((hasDerivAt_id time).mul_const (label - wall)).const_add wall)
    have curveDiff := hasDeriv_labelJet
      ((smooth radial hr _ (wallPath_mem (radial := radial) hz ht)).differentiableAt (by simp))
    simpa [Function.comp_def, mul_comm, wallIntegrand, pair] using curveDiff.comp time pathDiff
  have hcont : ContinuousOn (fun time => (label - wall) * wallIntegrand field (pair, time)) (Icc 0 1) := by
    apply continuousOn_const.mul
    intro time ht
    exact ((integrand_smooth smooth hr hz ht).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun time ht => hline time (by simpa [uIcc_of_le zero_le_one] using ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_const_mul] at integral
  simpa [dividedGap, pair, wallPath, vanish] using integral.symm

theorem dividedGap_wall (field : ℝ × ℝ → ℝ) (radial : ℝ) :
    dividedGap field (radial, wall) = labelJet field (radial, wall) := by
  simp [dividedGap, wallIntegrand, wallPath, MeasureTheory.integral_const,
    MeasureTheory.measureReal_restrict_apply]

end Cartan.Proof.BindingPolarCurvature
