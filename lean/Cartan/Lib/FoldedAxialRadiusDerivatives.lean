import Cartan.Lib.FoldedSignedParallelCoordinates

noncomputable section

open Set Function
open scoped ContDiff

namespace Cartan.FoldedAxialRadiusDerivatives

open Folded FoldedCenterPreparation FoldedSignedAxialSlice

def compactAxis (radius : ℝ) := radius / √(1 + radius ^ 2)

theorem compactAxis_sq (radius : ℝ) : compactAxis radius ^ 2 = radius ^ 2 / (1 + radius ^ 2) := by
  rw [compactAxis, div_pow, Real.sq_sqrt (by positivity)]

theorem compactAxis_lt (radius : ℝ) : compactAxis radius ^ 2 < 1 := by
  rw [compactAxis_sq, div_lt_one (by positivity)]
  linarith

def radiusSlice (data : MovingData) (rows : BandRows) (radius : ℝ) :=
  signedAngular data rows (compactAxis radius)

theorem radiusSlice_exp (data : MovingData) (rows : BandRows) (time : ℝ) :
    radiusSlice data rows (Real.exp time) = sectionSlice (roundSection data rows) time := by
  rw [FoldedSquareInverse.slice_eq_at_logSquare]
  change sliceAtSquare _ (compactAxis (Real.exp time) ^ 2) = _
  rw [compactAxis_sq]
  simp only [FoldedSquareInverse.logSquare, FoldedSlice.targetLevel, two_mul, Real.exp_add, pow_two]

private theorem pull_smooth {points : Field (Vec 3)} (site : ℝ × ℝ)
    (smooth : ContDiffAt ℝ ∞ (uncurry points) (compactAxis site.1, site.2)) :
    ContDiffAt ℝ ∞ (uncurry (fun radius => points (compactAxis radius))) site := by
  have pos : 0 < 1 + site.1 ^ 2 := by positivity
  have axis : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => compactAxis p.1) site :=
    contDiffAt_fst.div ((contDiffAt_const.add (contDiffAt_fst.pow 2)).sqrt pos.ne')
      (Real.sqrt_pos.mpr pos).ne'
  exact smooth.comp (f := fun p : ℝ × ℝ => (compactAxis p.1, p.2)) site (axis.prodMk contDiffAt_snd)

theorem radiusSlice_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) (site : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (uncurry (radiusSlice data rows)) site :=
  pull_smooth (points := signedAngular data rows) site
    (signedAngular_smooth tube rows cap buffer (compactAxis_lt site.1) site.2)

private theorem bounds_of_representation (physical points : Field (Vec 3))
    (smoothAt : ∀ site, ContDiffAt ℝ ∞ (uncurry physical) site)
    (rep : ∀ time, physical (Real.exp time) = points time)
    (regular : ∀ radius label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → deriv (physical radius) label ≠ 0) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ radius ∈ Ioo (0 : ℝ) 1, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      ‖derivAxis 0 points (Real.log radius) label‖ ≤ radius * bound ∧
        ‖derivAxis 1 points (Real.log radius) label‖ ≤ bound ∧
        0 < ‖derivAxis 1 points (Real.log radius) label‖ := by
  let rectangle := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (Real.pi / 6)
  have compact : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have uniform (axis : Fin 2) : ∃ bound : ℝ, ∀ p ∈ rectangle, ‖derivAxis axis physical p.1 p.2‖ ≤ bound :=
    compact.exists_bound_of_continuousOn (f := uncurry (derivAxis axis physical)) (fun p _ =>
      (FoldedRoundSectionRegularity.partial_smooth (smoothAt p) axis).continuousAt.continuousWithinAt)
  obtain ⟨radialBound, radial⟩ := uniform 0
  obtain ⟨angularBound, angular⟩ := uniform 1
  let bound := max 0 (max radialBound angularBound)
  refine ⟨bound, le_max_left .., ?_⟩
  intro radius hr label hl
  have inside : (radius, label) ∈ rectangle := ⟨Ioo_subset_Icc_self hr, Ioo_subset_Icc_self hl⟩
  have radiusEq := Real.exp_log hr.1
  have smooth : DifferentiableAt ℝ (fun arg => physical arg label) radius :=
    (smoothAt (radius, label)).differentiableAt (by simp) |>.comp
      (f := fun arg : ℝ => (arg, label)) radius (differentiableAt_id.prodMk (differentiableAt_const label))
  have radialEq : derivAxis 0 points (Real.log radius) label =
      radius • derivAxis 0 physical radius label := by
    have chain := (smooth.hasDerivAt.scomp_of_eq (Real.log radius) (Real.hasDerivAt_exp _) radiusEq.symm).deriv
    change deriv (fun arg => points arg label) (Real.log radius) =
      radius • deriv (fun arg => physical arg label) radius
    simpa only [comp_def, rep, radiusEq] using chain
  have angularEq : derivAxis 1 points (Real.log radius) label =
      deriv (physical radius) label := by
    change deriv (points (Real.log radius)) label = _
    rw [← rep, radiusEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [radialEq, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact mul_le_mul_of_nonneg_left ((radial _ inside).trans ((le_max_left ..).trans (le_max_right ..))) hr.1.le
  · rw [angularEq]
    exact (angular _ inside).trans ((le_max_right ..).trans (le_max_right ..))
  · rw [angularEq]
    exact norm_pos_iff.mpr (regular radius label hl)

theorem derivative_bounds {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (rows : BandRows) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ radius ∈ Ioo (0 : ℝ) 1, ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      let points := sectionSlice (roundSection data rows)
      ‖derivAxis 0 points (Real.log radius) label‖ ≤ radius * bound ∧
        ‖derivAxis 1 points (Real.log radius) label‖ ≤ bound ∧
        0 < ‖derivAxis 1 points (Real.log radius) label‖ := by
  apply bounds_of_representation (radiusSlice data rows) (sectionSlice (roundSection data rows))
    (radiusSlice_smooth tube rows cap buffer) (radiusSlice_exp data rows)
  intro radius label hl
  exact FoldedSignedParallelCoordinates.speed_signed buffer (compactAxis_lt radius)
    (show label ∈ FoldedSquareTube.labels from ⟨by linarith [hl.1, Real.pi_pos], hl.2.le⟩)

end Cartan.FoldedAxialRadiusDerivatives
