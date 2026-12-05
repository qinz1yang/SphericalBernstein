import Cartan.Lib.FoldedBindingFirstSpan
import Cartan.Lib.FoldedBindingPolynomials

noncomputable section

open Polynomial Set Finset
open scoped ContDiff

namespace Cartan.FoldedBindingAngle

open Folded FoldedBindingPolynomials

def sectionAngle (data : MovingData) (rows : BandRows) (radial sine : ℝ) : ℝ :=
  seedAngle firstScale secondScale data.seed radial sine + (√(native splineScale radial)) ^ 3 *
    ∑ band : Fin 96, legendre (2 * band.val + 1) sine * rows band (native splineScale radial)

private def term (scale : ℝ) (band : ℕ) (poly : ℝ[X]) (row : ℝ → ℝ) (pos : ℝ × ℝ) :=
  (√(stretch scale pos.1))⁻¹ ^ 3 * (stretch scale pos.1)⁻¹ ^ (3*band) * row pos.1 *
    homogeneous band (fun index => poly.coeff (2*index+1)) (pos.1, pos.2 ^ 2)

private theorem term_smooth {scale : ℝ} (positive : 0 < scale) (band : ℕ) (poly : ℝ[X]) {row : ℝ → ℝ}
    (smooth : ContDiffAt ℝ ∞ row 0) : ContDiffAt ℝ ∞ (term scale band poly row) (0, 0) := by
  have hs : stretch scale (0 : ℝ) = scale := by simp [stretch]
  have hr : ContDiffAt ℝ ∞ (fun pos : ℝ × ℝ => row pos.1) (0,0) :=
    smooth.comp (f := Prod.fst) (0,0) contDiffAt_fst
  have hh := homogeneous_smooth band (fun index => poly.coeff (2*index+1))
  unfold term stretch
  fun_prop (disch := simp [positive.ne', Real.sqrt_ne_zero'.mpr positive])

private theorem term_eq {scale radius : ℝ} (nonneg : 0 ≤ radius) (band : ℕ) (poly : ℝ[X])
    (degree : poly.natDegree ≤ 2*band+1) (oddEval : ∀ value, poly.eval (-value) = -poly.eval value)
    (row : ℝ → ℝ) (sine : ℝ) :
    (radius^3*sine) * term scale band poly row (radius^2, radius^3*sine) =
      (√(native scale (radius^2)))^3 * native scale (radius^2)^(3*band) * row (radius^2) * poly.eval sine := by
  unfold term native
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq nonneg]
  dsimp only
  rw [show ∀ a b c d f : ℝ, a * (b*c*d*f) = b*c*d*(a*f) by intros; ring]
  rw [odd_homogeneous poly band degree oddEval radius sine]
  simp only [div_eq_mul_inv, mul_pow]
  ring

theorem exists_smooth_factor (data : MovingData) (param : ℝ) (rows : BandRows)
    (cap : FoldedCenterPreparation.SmoothCapRows (fittedRows data param) rows) :
    ∃ factor : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ factor (0,0) ∧ ∀ radius sine : ℝ, 0 ≤ radius →
      native splineScale (radius^2) ∈ Icc 0 (clampedKnot 512 14 / 2) →
      sectionAngle data rows (radius^2) sine = radius^3*sine * factor (radius^2,radius^3*sine) := by
  choose pieces agrees using FoldedBindingFirstSpan.capRows_factor cap
  let seedTerm (band : Fin 12) := term secondScale band.val (Chebyshev.T ℝ (2*band.val+1 : ℕ))
    (radialRowAt firstScale (data.seed.rows band))
  let rowTerm (band : Fin 96) := term splineScale band.val (legendrePoly (2*band.val+1))
    (fun radial => (pieces band).eval (native splineScale radial))
  have seedSmooth (band : Fin 12) : ContDiffAt ℝ ∞ (seedTerm band) (0,0) :=
    term_smooth (by norm_num [secondScale]) _ _ (row_at_zero _ (by norm_num [firstScale]))
  have rowSmooth (band : Fin 96) : ContDiffAt ℝ ∞ (rowTerm band) (0,0) := by
    apply term_smooth (by norm_num [splineScale])
    refine ((pieces band).contDiff_aeval ∞).contDiffAt.comp 0 ?_
    exact contDiffAt_id.div (by unfold stretch; fun_prop) (by norm_num [stretch, splineScale])
  refine ⟨fun pos => (∑ band, seedTerm band pos) + ∑ band, rowTerm band pos, by fun_prop, ?_⟩
  intro radius sine nonneg inside
  simp only [sectionAngle, seedAngle, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro band _
    have hh := term_eq (scale := secondScale) nonneg band.val (Chebyshev.T ℝ (2*band.val+1 : ℕ))
      (by rw [Chebyshev.natDegree_T]; exact Nat.le_refl _) (FoldedSlice.cheb_odd_neg band.val) (radialRowAt firstScale (data.seed.rows band)) sine
    change _ = _ * term _ _ _ _ _
    rw [hh]; unfold cheb; ring
  · apply Finset.sum_congr rfl
    intro band _
    have hh := term_eq (scale := splineScale) nonneg band.val (legendrePoly (2*band.val+1))
      (legendrePoly_degree _) (fun value => by simpa only [legendrePoly_eval] using FoldedSlice.legendre_odd_neg band.val value)
      (fun radial => (pieces band).eval (native splineScale radial)) sine
    change _ = _ * term _ _ _ _ _
    rw [hh, legendrePoly_eval, agrees band _ inside]; ring

end Cartan.FoldedBindingAngle
