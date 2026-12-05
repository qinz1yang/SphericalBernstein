import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.InteriorSobolev.Calculus.Cutoff.Compact
import Cartan.Lib.InteriorSobolev.Sobolev.Nirenberg.H2Regularity.Defs
import Cartan.Lib.WeakTraceBallApproximation

noncomputable section

open Set MeasureTheory Filter InnerProductSpace Metric
open scoped ContDiff Topology

namespace Cartan.WeakTraceInteriorCoefficients

open DivergenceJets WeakTraceBallApproximation
open TraceRegularity.Analysis.Sobolev.NirenbergEuclidean

variable {dim : ℕ} [NeZero dim] {domain : Set (Vec dim)}

theorem smooth_extension (domainOpen : IsOpen domain) {operator : Vec dim → Vec dim →L[ℝ] Vec dim}
    (smooth : ContDiff ℝ ∞ operator)
    (symmetric : ∀ point ∈ domain, ∀ first second,
      inner ℝ (operator point first) second = inner ℝ first (operator point second))
    (elliptic : ∀ point ∈ domain, ∀ vector, ‖vector‖ ^ 2 ≤ inner ℝ vector (operator point vector))
    {compact : Set (Vec dim)} (compactClosed : IsCompact compact) (inside : compact ⊆ domain) :
    ∃ extended : SmoothEllipticBilinearForm dim univ,
      EqOn (fun point => actionMatrix (operator point)) extended.a compact := by
  obtain ⟨weight, weightSmooth, _, one, support, rangeBound⟩ :=
    TraceRegularity.Analysis.exists_bump_compact compactClosed domainOpen inside
  let mixed := fun point => weight point • operator point + (1 - weight point) • ContinuousLinearMap.id ℝ (Vec dim)
  have mixedSmooth : ContDiff ℝ ∞ mixed := (weightSmooth.smul smooth).add
    ((contDiff_const.sub weightSmooth).smul contDiff_const)
  have evaluate (point vector) : mixed point vector = weight point • operator point vector +
      (1 - weight point) • vector := rfl
  have mixedSym (point first second) : inner ℝ (mixed point first) second = inner ℝ first (mixed point second) := by
    simp only [evaluate, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    by_cases member : point ∈ domain
    · rw [symmetric point member]
    · simp [image_eq_zero_of_notMem_tsupport (f := weight) (fun inSupport => member (support inSupport))]
  have mixedCoercive (point vector) : ‖vector‖ ^ 2 ≤ inner ℝ vector (mixed point vector) := by
    rw [evaluate, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases member : point ∈ domain
    · have gain := mul_le_mul_of_nonneg_left (elliptic point member vector) (rangeBound (mem_range_self point)).1
      linarith
    · simp [image_eq_zero_of_notMem_tsupport (f := weight) (fun inSupport => member (support inSupport))]
  let extended : SmoothEllipticBilinearForm dim univ := {
    a := fun point => actionMatrix (mixed point)
    c := 0
    symm := fun point row column => by
      simpa [actionMatrix, axis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
        using mixedSym point (axis column) (axis row)
    smooth_a := fun row column => (EuclideanSpace.proj row (𝕜 := ℝ)).contDiff.comp
      (mixedSmooth.clm_apply (contDiff_const (c := axis column)))
    smooth_c := contDiff_const
    lam := 1
    capLam := 1
    ellipticity_pos := zero_lt_one
    ellipticity_le_upper := le_rfl
    coercive := fun point _ vector => by simpa only [one_mul, actionMatrix_apply] using mixedCoercive point vector }
  refine ⟨extended, ?_⟩
  intro point member
  change actionMatrix (operator point) = actionMatrix (mixed point)
  have weightOne : weight point = 1 := one.self_of_nhdsSet member
  apply congrArg actionMatrix
  apply ContinuousLinearMap.ext
  intro vector
  rw [evaluate, weightOne, one_smul, sub_self, zero_smul, add_zero]

theorem normalized_on_ball {center : Vec dim} {radius lower bound : ℝ} {data : SmoothData dim}
    (lowerPos : 0 < lower) (control : Control (ball center radius) lower bound data) :
    ∃ coeff : DeGiorgi.EllipticCoeff dim (ball center radius),
      (∀ point ∈ ball center radius, ∀ vector,
        DeGiorgi.matMulE (coeff.a point) vector = lower⁻¹ • data.principal point vector) ∧
      ∀ compact : Set (Vec dim), IsCompact compact → compact ⊆ ball center radius →
        ∃ extended : SmoothEllipticBilinearForm dim univ, EqOn coeff.a extended.a compact := by
  let operator := fun point => lower⁻¹ • data.principal point
  have smooth : ContDiff ℝ ∞ operator := (contDiff_const (c := lower⁻¹)).smul data.principalSmooth
  have symmetric (point) (member : point ∈ ball center radius) (first second) :
      inner ℝ (operator point first) second = inner ℝ first (operator point second) := by
    simp only [operator, ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      control.symmetric point member]
  have elliptic (point) (member : point ∈ ball center radius) (vector) :
      ‖vector‖ ^ 2 ≤ inner ℝ vector (operator point vector) := by
    have estimate := mul_le_mul_of_nonneg_left (control.elliptic point member vector) (inv_nonneg.mpr lowerPos.le)
    simpa only [operator, ContinuousLinearMap.smul_apply, real_inner_smul_right,
      ← mul_assoc, inv_mul_cancel₀ lowerPos.ne', one_mul,
      real_inner_comm (data.principal point vector) vector] using estimate
  obtain ⟨cap, capBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn smooth.continuous.continuousOn
  obtain ⟨coeff, _, action⟩ := exists_normalizedCoeff isOpen_ball (le_max_left 1 cap)
    (operator := operator) (fun row column => ((EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp
      (smooth.continuous.clm_apply (continuous_const (y := axis column)))).continuousOn) elliptic
    (fun point member vector => (operator point).le_opNorm vector |>.trans
      (mul_le_mul_of_nonneg_right ((capBound point (ball_subset_closedBall member)).trans (le_max_right 1 cap)) (norm_nonneg _)))
  refine ⟨coeff.1, action, ?_⟩
  intro compact compactClosed inside
  obtain ⟨extended, eqMatrix⟩ := smooth_extension isOpen_ball smooth symmetric elliptic compactClosed inside
  refine ⟨extended, ?_⟩
  intro point member
  refine Eq.trans ?_ (eqMatrix member)
  ext row column
  have entry := congrArg (fun vector : Vec dim => vector row) (action point (inside member) (axis column))
  simpa [actionMatrix, axis, DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single_apply] using entry

end Cartan.WeakTraceInteriorCoefficients
