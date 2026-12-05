import Cartan.Lib.CompactScalarGraphRoots
import Cartan.Lib.FoldedAxialRadiusDerivatives
import Cartan.Lib.FoldedSharpContinuation

noncomputable section

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1600000

namespace Cartan.FoldedOuterSlopeTransfer

open Folded SharpContinuation FoldedCenterPreparation FoldedAxialRadiusDerivatives

attribute [local irreducible] roundSection sectionSlice

abbrev Plane := ℝ × ℝ

def pull (profile : Plane → ℝ) : Field ℝ := fun logq label => profile (Real.exp logq, label)

def weight (param radius : ℝ) := √(radius ^ 2 + param)

theorem scaled_rate {param : ℝ} (positive : 0 < param) (logq : ℝ) :
    timeRate param logq * Real.exp logq = weight param (Real.exp logq) := by
  rw [timeRate, weight, two_mul, Real.exp_add, ← sq, ← Real.sqrt_sq (Real.exp_pos logq).le]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_sq (Real.exp_pos logq).le]
  field_simp

def lengthSlope (param : ℝ) (physical : Field (Vec 3)) (point : Plane) (gain : ℝ) (jet : Plane →L[ℝ] ℝ) :=
  let tangent := derivAxis 1 physical point.1 point.2
  let velocity := weight param point.1 • derivAxis 0 physical point.1 point.2
  let drift := ⟪velocity, tangent⟫_ℝ / ‖tangent‖ ^ 2
  √((weight param point.1 * jet (1, 0) - drift * jet (0, 1)) ^ 2 * gain + (jet (0, 1)) ^ 2 / ‖tangent‖ ^ 2)

theorem continuous_slope {param : ℝ} {physical : Field (Vec 3)} {point : Plane}
    (smooth : ContDiffAt ℝ ∞ (uncurry physical) point) (nonzero : derivAxis 1 physical point.1 point.2 ≠ 0)
    (gain : ℝ) (jet : Plane →L[ℝ] ℝ) :
    ContinuousAt (fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) =>
      lengthSlope param physical args.1.1 args.1.2 args.2) ((point, gain), jet) := by
  have tangent := (FoldedRoundSectionRegularity.partial_smooth smooth (1 : Fin 2)).continuousAt
  have radial := (FoldedRoundSectionRegularity.partial_smooth smooth (0 : Fin 2)).continuousAt
  have tp := tangent.comp (x := ((point, gain), jet)) (f := fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) => args.1.1)
    continuousAt_fst.fst
  have rp := radial.comp (x := ((point, gain), jet)) (f := fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) => args.1.1)
    continuousAt_fst.fst
  have wp : ContinuousAt (fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) => weight param args.1.1.1) ((point, gain), jet) :=
    ((continuousAt_fst.fst.fst.pow 2).add continuousAt_const).sqrt
  have denom := pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero)
  have drift := (((wp.smul rp).inner tp).div (tp.norm.pow 2) denom)
  have xjet := continuousAt_snd (p := ((point, gain), jet)) |>.clm_apply (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
  have yjet := continuousAt_snd (p := ((point, gain), jet)) |>.clm_apply (continuousAt_const (y := ((0 : ℝ), (1 : ℝ))))
  exact ((((wp.mul xjet).sub (drift.mul yjet)).pow 2 |>.mul continuousAt_fst.snd).add
    ((yjet.pow 2).div (tp.norm.pow 2) denom)) |>.sqrt

theorem slope_eq {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {profile : Plane → ℝ} (logq label : ℝ) (diff : DifferentiableAt ℝ profile (Real.exp logq, label)) :
    let point := (Real.exp logq, label)
    let sl := measureSlice (sectionSlice (roundSection data rows)) param logq label
    √(slopeSq param (roundSection data rows) (pull profile) logq label) =
      lengthSlope param (radiusSlice data rows) point (1 + sl.speed ^ 2)⁻¹ (fderiv ℝ profile point) := by
  let point := (Real.exp logq, label)
  let physical := radiusSlice data rows
  let points := sectionSlice (roundSection data rows)
  have rep (time : ℝ) : physical (Real.exp time) = points time := radiusSlice_exp data rows time
  have mapS := radiusSlice_smooth tube rows cap buffer point
  have physD : DifferentiableAt ℝ (fun arg => physical arg label) (Real.exp logq) :=
    (mapS.differentiableAt (by simp)).comp (f := fun arg : ℝ => (arg, label)) _
      (differentiableAt_id.prodMk (differentiableAt_const label))
  have tangent : derivAxis 1 points logq label = derivAxis 1 physical point.1 label := by
    change deriv (points logq) label = deriv (physical (Real.exp logq)) label
    rw [rep]
  have vel : timeRate param logq • derivAxis 0 points logq label =
      weight param point.1 • derivAxis 0 physical point.1 label := by
    have radial : derivAxis 0 points logq label = Real.exp logq • derivAxis 0 physical point.1 label := by
      change deriv (fun arg => points arg label) logq = Real.exp logq • deriv (fun arg => physical arg label) (Real.exp logq)
      simpa only [comp_def, rep] using (physD.hasDerivAt.scomp logq (Real.hasDerivAt_exp logq)).deriv
    rw [radial, smul_smul, scaled_rate positive]
  have first : derivAxis 0 (pull profile) logq label =
      Real.exp logq * fderiv ℝ profile point (1, 0) := by
    have line := diff.hasFDerivAt.comp_hasDerivAt logq ((Real.hasDerivAt_exp logq).prodMk (hasDerivAt_const logq label))
    change deriv (fun time => profile (Real.exp time, label)) logq = _
    refine line.deriv.trans ?_
    change fderiv ℝ profile point (Real.exp logq, 0) = _
    rw [show (Real.exp logq, (0 : ℝ)) = Real.exp logq • (1, (0 : ℝ)) by simp, map_smul, smul_eq_mul]
  have second : derivAxis 1 (pull profile) logq label = fderiv ℝ profile point (0, 1) :=
    (diff.hasFDerivAt.comp_hasDerivAt label ((hasDerivAt_const label (Real.exp logq)).prodMk (hasDerivAt_id _))).deriv
  let sl := measureSlice points param logq label
  have lenEq : sl.length = ‖derivAxis 1 physical point.1 label‖ := congrArg norm tangent
  have driftEq : sl.drift = ⟪weight param point.1 • derivAxis 0 physical point.1 label,
      derivAxis 1 physical point.1 label⟫_ℝ / ‖derivAxis 1 physical point.1 label‖^2 := by
    change ⟪timeRate param logq • derivAxis 0 points logq label, derivAxis 1 points logq label⟫_ℝ / _ = _
    rw [tangent, vel]
  change √((timeRate param logq * derivAxis 0 (pull profile) logq label - sl.drift * derivAxis 1 (pull profile) logq label)^2 /
    (1 + sl.speed^2) + (derivAxis 1 (pull profile) logq label)^2 / sl.length^2) = lengthSlope param physical point _ _
  rw [first, second, ← mul_assoc, scaled_rate positive, lenEq, driftEq, div_eq_mul_inv]
  rfl

theorem tolerance {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (center : Plane → ℝ) (centerS : ContDiff ℝ ∞ center) (top : ℝ) : ∃ epsilon > (0 : ℝ),
    ∀ (profile : Plane → ℝ) (logq label : ℝ), Real.exp logq ≤ top → label ∈ labels →
      DifferentiableAt ℝ profile (Real.exp logq, label) →
      ‖fderiv ℝ profile (Real.exp logq, label) - fderiv ℝ center (Real.exp logq, label)‖ < epsilon →
      √(slopeSq param (roundSection data rows) (pull center) logq label) ≤ 83 / 10 ^ 7 →
      √(slopeSq param (roundSection data rows) (pull profile) logq label) ≤ 1 / 120000 := by
  let physical := radiusSlice data rows
  let compact := (Icc (0 : ℝ) top ×ˢ labels) ×ˢ Icc (0 : ℝ) 1
  have hc : IsCompact compact := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let diff := fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) =>
    lengthSlope param physical args.1.1 args.1.2 (fderiv ℝ center args.1.1 + args.2) -
    lengthSlope param physical args.1.1 args.1.2 (fderiv ℝ center args.1.1)
  let margin : ℝ := 1 / 120000 - 83 / 10^7
  have around (point : Plane × ℝ) (member : point ∈ compact) : ∀ᶠ pair in 𝓝 (point, (0 : Plane →L[ℝ] ℝ)), diff pair < margin := by
    let origin := (point, (0 : Plane →L[ℝ] ℝ))
    have regular : derivAxis 1 physical point.1.1 point.1.2 ≠ 0 :=
      FoldedSignedParallelCoordinates.speed_signed buffer (compactAxis_lt _) member.1.2
    have sj := continuous_slope (param := param) (radiusSlice_smooth tube rows cap buffer point.1) regular point.2 (fderiv ℝ center point.1)
    have cj : ContinuousAt (fun p : (Plane × ℝ) × (Plane →L[ℝ] ℝ) => fderiv ℝ center p.1.1) origin :=
      (centerS.continuous_fderiv (by simp)).continuousAt.comp (x := origin) continuousAt_fst.fst
    have changed : ContinuousAt (fun p : (Plane × ℝ) × (Plane →L[ℝ] ℝ) => (p.1, fderiv ℝ center p.1.1 + p.2)) origin :=
      continuousAt_fst.prodMk (cj.add continuousAt_snd)
    have other := (show ContinuousAt (fun args : (Plane × ℝ) × (Plane →L[ℝ] ℝ) =>
      lengthSlope param physical args.1.1 args.1.2 args.2) (point, fderiv ℝ center point.1 + 0) by simpa only [add_zero] using sj)
    have dc : ContinuousAt diff origin := (other.comp (x := origin) changed).sub
      (sj.comp (x := origin) (continuousAt_fst.prodMk cj))
    exact dc.eventually_lt_const (by simp [diff, origin, margin]; norm_num)
  obtain ⟨region, _, incl, epsilon, epsPos, estimate⟩ := CompactScalarGraphRoots.uniform_neighborhood hc around
  refine ⟨epsilon, epsPos, ?_⟩
  intro profile logq label inside valid smooth close improved
  let point := (Real.exp logq, label)
  let sl := measureSlice (sectionSlice (roundSection data rows)) param logq label
  let gain := (1 + sl.speed ^ 2)⁻¹
  have gainMem : gain ∈ Icc 0 1 := ⟨by dsimp [gain]; positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg sl.speed])⟩
  have member : (point, gain) ∈ compact := ⟨⟨⟨(Real.exp_pos _).le, inside⟩, valid⟩, gainMem⟩
  have near := estimate _ (incl member) (fderiv ℝ profile point - fderiv ℝ center point) (by simpa only [dist_zero_right] using close)
  change lengthSlope param physical point gain (_ + (_ - _)) - lengthSlope param physical point gain _ < margin at near
  rw [add_sub_cancel] at near
  rw [slope_eq positive tube cap buffer _ _ smooth]
  rw [slope_eq positive tube cap buffer _ _ (centerS.differentiable (by simp) _)] at improved
  change lengthSlope param physical point gain _ ≤ _ at improved ⊢
  dsimp only [margin] at near
  linarith

end Cartan.FoldedOuterSlopeTransfer
