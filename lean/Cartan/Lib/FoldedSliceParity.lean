import Cartan.Defs

noncomputable section

open Set

namespace Cartan.FoldedSlice

theorem cheb_odd_neg (band : ℕ) (sine : ℝ) :
    cheb (2 * band + 1) (-sine) = -cheb (2 * band + 1) sine := by
  simp only [cheb, Polynomial.Chebyshev.T_eval_neg]
  rw [Int.negOnePow_odd _ (by exact_mod_cast (show Odd (2 * band + 1) from ⟨band, by omega⟩))]
  simp

theorem legendre_odd_neg (band : ℕ) (sine : ℝ) :
    legendre (2 * band + 1) (-sine) = -legendre (2 * band + 1) sine := by
  change Polynomial.aeval ((1 - -sine) / 2) _ = -Polynomial.aeval ((1 - sine) / 2) _
  rw [Polynomial.shiftedLegendre_eval_symm]
  rw [show (1 - (1 - -sine) / 2) = (1 - sine) / 2 by ring]
  simp [pow_add, pow_mul]

theorem normalAngle_neg (seed : Seed) (profile : Profile) (param : ℂ) (radial sine : ℝ) :
    normalAngle seed profile param radial (-sine) = -normalAngle seed profile param radial sine := by
  simp [normalAngle, seedAngle, cheb_odd_neg, legendre_odd_neg, Finset.sum_neg_distrib]
  ring

theorem targetSq_congr_sine_sq (data : MovingData) (param radial : ℝ) {label other : ℝ}
    (equal : Real.sin (3 * label) ^ 2 = Real.sin (3 * other) ^ 2) :
    targetSq data param radial label = targetSq data param radial other := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with same | negated
  · simp [targetSq, axialScale, same]
  · simp [targetSq, axialScale, negated, normalAngle_neg]

theorem sourceBeta_neg (data : MovingData) (param logq label : ℝ) :
    sourceBeta data param logq (-label) = sourceBeta data param logq label := by
  have h (radial : ℝ) := targetSq_congr_sine_sq data param radial (label := -label)
    (other := label) (by simp)
  simp only [sourceBeta, h]

theorem fitControl_real (profile : Profile) (band : Fin 96) (index : Fin 525) (param : ℝ) :
    fitControl profile band index (param : ℂ) =
      ((if index.val < min (3 * band.val) 14 then 0 else
        ∑ site : Fin 31, (profile.ordinates site band index : ℝ) *
          ∏ other ∈ Finset.univ.erase site,
            (param - (profile.sites other : ℝ)) / ((profile.sites site : ℝ) - (profile.sites other : ℝ)) : ℝ) : ℂ) := by
  unfold fitControl
  split_ifs <;> push_cast <;> rfl

theorem normalAngle_real (seed : Seed) (profile : Profile) (param radial sine : ℝ) :
    ((normalAngle seed profile (param : ℂ) radial sine).re : ℂ) =
      normalAngle seed profile (param : ℂ) radial sine := by
  simp only [normalAngle, fitControl_real, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, Complex.ofReal_re]

end Cartan.FoldedSlice
