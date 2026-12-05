import Cartan.Lib.SchauderCompactEllipticity

noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedSheetCompactCoefficients

open DivergenceJets

private theorem parameter_jet_regular {Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {field : ℝ → Base → Target} {place : ℝ × Base}
    (smooth : ContDiffAt ℝ ∞ (uncurry field) place) (order : ℕ) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × Base => iteratedFDeriv ℝ order (field pair.1) pair.2) place := by
  induction order with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, comp_def, uncurry, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (continuousMultilinearCurryFin0 ℝ Base Target).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp place smooth
  | succ order previous =>
    have larger := previous.comp (f := fun pair : (ℝ × Base) × Base => (pair.1.1, pair.2))
      (place, place.2) (by fun_prop)
    have derivative : ContDiffAt ℝ ∞ (fun pair : ℝ × Base => fderiv ℝ
        (iteratedFDeriv ℝ order (field pair.1)) pair.2) place :=
      ContDiffAt.fderiv (f := fun pair : ℝ × Base => iteratedFDeriv ℝ order (field pair.1))
        larger contDiffAt_snd (by simp)
    simpa only [iteratedFDeriv_succ_eq_comp_left, comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (order + 1) => Base) Target).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp place derivative

def box (dim : ℕ) (parameters : Set ℝ) (radius height slope : ℝ) : Set (ℝ × Jet dim) :=
  parameters ×ˢ (closedBall 0 radius ×ˢ (Icc (-height) height ×ˢ closedBall 0 slope))

private theorem slope_regular {dim : ℕ} {flux : ℝ → Jet dim → Space dim} {place : ℝ × Jet dim}
    (regular : ContDiffAt ℝ ∞ (uncurry flux) place) :
    ContinuousAt (fun loc : ℝ × Jet dim => slopeDerivative (flux loc.1) loc.2) place := by
  let read := fun (loc : ℝ × Jet dim) (slope : Space dim) => flux loc.1 (loc.2.1, loc.2.2.1, slope)
  let sectionSlope := fun loc : ℝ × Jet dim => loc.2.2.2
  have pairSmooth : ContDiffAt ℝ ∞ (fun pair : (ℝ × Jet dim) × Space dim =>
      (pair.1.1, pair.1.2.1, pair.1.2.2.1, pair.2)) (place, sectionSlope place) := by fun_prop
  have smooth : ContDiffAt ℝ ∞ (uncurry read) (place, sectionSlope place) :=
    (ContDiffAt.comp (g := uncurry flux) (f := fun pair : (ℝ × Jet dim) × Space dim =>
      (pair.1.1, pair.1.2.1, pair.1.2.2.1, pair.2)) (place, sectionSlope place) regular pairSmooth)
  have result : ContDiffAt ℝ 0 (fun loc => fderiv ℝ (read loc) (sectionSlope loc)) place :=
    ContDiffAt.fderiv (f := read) (g := sectionSlope) smooth (by dsimp [sectionSlope]; fun_prop) (by simp)
  exact result.continuousAt

private theorem tube_in_box {dim : ℕ} {parameters : Set ℝ} {param radius heightCap slopeCap buffer : ℝ}
    (allowed : param ∈ parameters) {graph : Space dim → ℝ}
    (height : ∀ base ∈ ball 0 radius, |graph base| ≤ heightCap)
    (slope : ∀ base ∈ ball 0 radius, ‖gradient graph base‖ ≤ slopeCap)
    {jet : Jet dim} (member : jet ∈ jetTube (ball 0 radius) graph buffer) :
    (param, jet) ∈ box dim parameters radius (heightCap + buffer) (slopeCap + buffer) := by
  obtain ⟨base, sample, sampleIn, near⟩ := member
  change max (dist jet.1 sample) (max (dist jet.2.1 (graph sample)) (dist jet.2.2 (gradient graph sample))) < buffer at near
  obtain ⟨scalar, vector⟩ := max_lt_iff.mp (max_lt_iff.mp near).2
  have heightLe : |jet.2.1| ≤ heightCap + buffer := by
    have tri := dist_triangle jet.2.1 (graph sample) 0
    simp only [Real.dist_0_eq_abs] at tri
    linarith [height sample sampleIn]
  have slopeLe : ‖jet.2.2‖ ≤ slopeCap + buffer := by
    have tri := dist_triangle jet.2.2 (gradient graph sample) 0
    simp only [dist_zero_right] at tri
    linarith [slope sample sampleIn]
  exact ⟨allowed, ball_subset_closedBall base, abs_le.mp heightLe, mem_closedBall_zero_iff.mpr slopeLe⟩

theorem uniform_control {dim : ℕ} {parameters : Set ℝ} (compactParams : IsCompact parameters)
    {radius heightCap slopeCap buffer : ℝ}
    (flux : ℝ → Jet dim → Space dim) (source : ℝ → Jet dim → ℝ)
    (regular : ∀ place ∈ box dim parameters radius (heightCap + buffer) (slopeCap + buffer),
      ContDiffAt ℝ ∞ (uncurry flux) place ∧ ContDiffAt ℝ ∞ (uncurry source) place)
    (symmetric : ∀ place ∈ box dim parameters radius (heightCap + buffer) (slopeCap + buffer), ∀ left right,
      ⟪slopeDerivative (flux place.1) place.2 left, right⟫_ℝ = ⟪left, slopeDerivative (flux place.1) place.2 right⟫_ℝ)
    (positive : ∀ place ∈ box dim parameters radius (heightCap + buffer) (slopeCap + buffer), ∀ vec ≠ 0,
      0 < ⟪slopeDerivative (flux place.1) place.2 vec, vec⟫_ℝ) :
    ∃ (lower upper : ℝ) (caps : ℕ → ℝ), 0 < lower ∧ lower ≤ upper ∧
      ∀ param ∈ parameters, ∀ graph : Space dim → ℝ, ContDiffOn ℝ 3 graph (ball 0 radius) →
        (∀ base ∈ ball 0 radius, |graph base| ≤ heightCap) → (∀ base ∈ ball 0 radius, ‖gradient graph base‖ ≤ slopeCap) →
        (∀ base ∈ ball 0 radius, divergence (flux param) graph base = source param (firstJet graph base)) →
        ControlledEquation (ball 0 radius) (max heightCap slopeCap) buffer lower upper caps (flux param) (source param) graph := by
  let region := box dim parameters radius (heightCap + buffer) (slopeCap + buffer)
  have compact : IsCompact region := compactParams.prod ((isCompact_closedBall ..).prod
    (isCompact_Icc.prod (isCompact_closedBall ..)))
  have slopeContinuous : ContinuousOn (fun place : ℝ × Jet dim => slopeDerivative (flux place.1) place.2) region :=
    fun place member => (slope_regular (flux := flux) (place := place) (regular place member).1).continuousWithinAt
  obtain ⟨lower, upper, lowerPos, ordered, elliptic⟩ :=
    SchauderCompactEllipticity.uniform_bounds (dim := dim)
      (coeff := fun place : ℝ × Jet dim => slopeDerivative (flux place.1) place.2) compact slopeContinuous positive
  have bound (order : ℕ) : ∃ cap : ℝ, ∀ place ∈ region,
      ‖iteratedFDeriv ℝ order (flux place.1) place.2‖ ≤ cap ∧
      ‖iteratedFDeriv ℝ order (source place.1) place.2‖ ≤ cap := by
    obtain ⟨left, leftBound⟩ := compact.exists_bound_of_continuousOn (f := fun place =>
      iteratedFDeriv ℝ order (flux place.1) place.2) (fun place member =>
        (parameter_jet_regular (field := flux) (place := place) (regular place member).1 order).continuousAt.continuousWithinAt)
    obtain ⟨right, rightBound⟩ := compact.exists_bound_of_continuousOn (f := fun place =>
      iteratedFDeriv ℝ order (source place.1) place.2) (fun place member =>
        (parameter_jet_regular (field := source) (place := place) (regular place member).2 order).continuousAt.continuousWithinAt)
    exact ⟨max left right, fun place member => ⟨(leftBound place member).trans (le_max_left ..),
      (rightBound place member).trans (le_max_right ..)⟩⟩
  choose caps capBound using bound
  refine ⟨lower, upper, caps, lowerPos, ordered, ?_⟩
  intro param allowed graph smooth height slope equation
  have included {jet : Jet dim} (member : jet ∈ jetTube (ball 0 radius) graph buffer) : (param, jet) ∈ region :=
    tube_in_box (dim := dim) (graph := graph) (jet := jet) allowed height slope member
  refine { regular := smooth
           height := ?_
           slope := ?_
           equation := equation
           coefficients := ?_
           derivatives := ?_
           symmetric := ?_
           elliptic := ?_ }
  · exact fun base member => (height base member).trans (le_max_left _ _)
  · exact fun base member => (slope base member).trans (le_max_right _ _)
  · intro jet member
    have slice : ContDiffAt ℝ ∞ (fun arg : Jet dim => (param, arg)) jet := contDiffAt_const.prodMk contDiffAt_id
    obtain ⟨fluxReg, sourceReg⟩ := regular (param, jet) (included (jet := jet) member)
    exact ⟨ContDiffAt.comp (g := uncurry flux) jet fluxReg slice,
      ContDiffAt.comp (g := uncurry source) jet sourceReg slice⟩
  · exact fun order jet member => capBound order (param, jet) (included (jet := jet) member)
  · exact fun jet member => symmetric (param, jet) (included (jet := jet) member)
  · exact fun jet member => elliptic (param, jet) (included (jet := jet) member)

end Cartan.FoldedSheetCompactCoefficients
