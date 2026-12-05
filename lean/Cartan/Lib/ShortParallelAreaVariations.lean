import Cartan.Lib.ShortParallelDensityCompactBounds

noncomputable section

open Set Real
open scoped ContDiff

namespace Cartan.ShortParallelAreaVariations

open PhysicalDistanceMassForms ShortParallelDensityCompactBounds

variable {size : ℕ}

def line (base direction test : Jet size) (outer inner : ℝ) := base + outer • direction + inner • test

def density (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size) (outer inner : ℝ) :=
  weight * areaRatio curv (line base direction test outer inner)

def flux (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size) (outer inner : ℝ) :=
  weight * first (curv, line base direction test outer inner) test

def mixed (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size) (outer : ℝ) :=
  weight * second (curv, line base direction test outer 0) direction test

theorem affine_bounds {base direction test : Jet size} {cap : ℝ} (capOne : 1 ≤ cap)
    (baseBound : ‖base‖ ≤ cap) (directionBound : ‖direction‖ ≤ cap) (testBound : ‖test‖ ≤ cap)
    (small : |base.1| ≤ 1 / 320000) {outer inner : ℝ}
    (ho : |outer| ≤ 1 / (1000000 * cap)) (hi : |inner| ≤ 1 / (1000000 * cap)) :
    |(line base direction test outer inner).1| ≤ 1 / 100000 ∧ ‖line base direction test outer inner‖ ≤ 3 * cap := by
  have capPos : 0 < cap := zero_lt_one.trans_le capOne
  have times {param : ℝ} (h : |param| ≤ 1 / (1000000 * cap)) (vec : Jet size) (hv : ‖vec‖ ≤ cap) :
      ‖param • vec‖ ≤ 1 / 1000000 := by
    rw [norm_smul, Real.norm_eq_abs]
    apply (mul_le_mul h hv (norm_nonneg _) (by positivity)).trans_eq
    field_simp
  have outerNorm := times ho direction directionBound
  have innerNorm := times hi test testBound
  have onHeight (vec : Jet size) : |vec.1| ≤ ‖vec‖ := norm_fst_le vec
  have firstNorm := (onHeight (outer • direction)).trans outerNorm
  have secondNorm := (onHeight (inner • test)).trans innerNorm
  constructor
  · change |base.1 + (outer • direction).1 + (inner • test).1| ≤ _
    linarith only [abs_add_le (base.1 + (outer • direction).1) (inner • test).1,
      abs_add_le base.1 (outer • direction).1, small, firstNorm, secondNorm]
  · have hh := (norm_add_le (base + outer • direction) (inner • test)).trans
      (add_le_add (norm_add_le base (outer • direction)) le_rfl)
    change ‖base + outer • direction + inner • test‖ ≤ _
    linarith only [hh, outerNorm, innerNorm, baseBound, capOne]

theorem rates (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size)
    (outer inner : ℝ) (hc : ‖curv‖ ≤ 67) (short : |(line base direction test outer inner).1| ≤ 1 / 100000) :
    HasDerivAt (density weight curv base direction test outer) (flux weight curv base direction test outer inner) inner := by
  have reg := regular (arg := (curv, line base direction test outer inner)) hc short
  have slice : ContDiffAt ℝ ∞ (areaRatio curv) (line base direction test outer inner) :=
    reg.comp (f := fun arg : Jet size => (curv, arg)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have affine : HasDerivAt (line base direction test outer) test inner := by
    change HasDerivAt (fun step : ℝ => (base + outer • direction) + step • test) test inner
    simpa only [id_eq, one_smul] using ((hasDerivAt_id inner).smul_const test).const_add (base + outer • direction)
  exact ((slice.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt inner affine).const_mul weight

theorem mixed_rate (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size)
    (outer : ℝ) (hc : ‖curv‖ ≤ 67) (short : |(line base direction test outer 0).1| ≤ 1 / 100000) :
    HasDerivAt (fun step => flux weight curv base direction test step 0)
      (mixed weight curv base direction test outer) outer := by
  have reg := regular (arg := (curv, line base direction test outer 0)) hc short
  have slice : ContDiffAt ℝ ∞ (areaRatio curv) (line base direction test outer 0) :=
    reg.comp (f := fun arg : Jet size => (curv, arg)) _ (contDiffAt_const.prodMk contDiffAt_id)
  have diff := (slice.fderiv_right (m := 1) (by simp)).differentiableAt (by decide)
  have affine : HasDerivAt (fun step => line base direction test step 0) direction outer := by
    simpa [line, id_def] using ((hasDerivAt_id outer).smul_const direction).const_add base
  exact (((ContinuousLinearMap.apply ℝ ℝ test).hasFDerivAt.comp_hasDerivAt outer
    (diff.hasFDerivAt.comp_hasDerivAt outer affine))).const_mul weight

theorem eval_bounds (cap upper : ℝ) (capOne : 1 ≤ cap) (upperPos : 0 ≤ upper) :
    ∃ bound : ℝ, ∀ (weight : ℝ) (curv : Fin size → ℝ) (base direction test : Jet size),
      |weight| ≤ upper → ‖curv‖ ≤ 67 → ‖base‖ ≤ cap → ‖direction‖ ≤ cap → ‖test‖ ≤ cap →
      |base.1| ≤ 1 / 320000 → ∀ outer inner, |outer| ≤ 1 / (1000000 * cap) → |inner| ≤ 1 / (1000000 * cap) →
        ‖density weight curv base direction test outer inner‖ ≤ bound ∧
        ‖flux weight curv base direction test outer inner‖ ≤ bound ∧ ‖mixed weight curv base direction test outer‖ ≤ bound := by
  obtain ⟨limit, nonneg, estimates⟩ := uniform_bounds size (3 * cap)
  let common := upper * limit * cap * cap
  have major : upper * limit ≤ upper * limit * cap := le_mul_of_one_le_right (mul_nonneg upperPos nonneg) capOne
  have major' : upper * limit * cap ≤ common := le_mul_of_one_le_right (by positivity) capOne
  refine ⟨common, fun weight curv base direction test hw hc hb hd ht small outer inner ho hi => ?_⟩
  have good := affine_bounds capOne hb hd ht small ho hi
  have goodZero := affine_bounds capOne hb hd ht small ho (inner := 0) (by rw [abs_zero]; positivity)
  obtain ⟨valueBound, firstBound, _⟩ := estimates (curv, line base direction test outer inner) hc good.1 good.2
  have secondBound := (estimates (curv, line base direction test outer 0) hc goodZero.1 goodZero.2).2.2
  constructor
  · exact (norm_mul_le _ _).trans ((mul_le_mul hw valueBound (norm_nonneg _) upperPos).trans (major.trans major'))
  constructor
  · have op := (first (curv, line base direction test outer inner)).le_opNorm test
    change ‖weight * _‖ ≤ _
    apply (norm_mul_le ..).trans
    exact (mul_le_mul hw (op.trans (mul_le_mul firstBound ht (norm_nonneg _) nonneg)) (norm_nonneg _) upperPos).trans
      (by rw [← mul_assoc]; exact major')
  · let operator := second (curv, line base direction test outer 0)
    have op := (operator direction).le_opNorm test
    have opBound := (operator.le_opNorm direction).trans (mul_le_mul secondBound hd (norm_nonneg _) nonneg)
    have contraction := op.trans (mul_le_mul opBound ht (norm_nonneg _) (mul_nonneg nonneg (zero_le_one.trans capOne)))
    apply (norm_mul_le ..).trans
    exact (mul_le_mul hw contraction (norm_nonneg _) upperPos).trans_eq (by dsimp [common]; ring)

end Cartan.ShortParallelAreaVariations
