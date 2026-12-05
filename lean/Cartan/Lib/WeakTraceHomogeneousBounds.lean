import Cartan.Lib.ClassicalDivergenceMoser
import Cartan.Lib.ScalarSecantSchauder
import Cartan.Lib.InteriorSchauderGain

noncomputable section

open Metric Set MeasureTheory Cartan.DivergenceJets Cartan.DivergenceJets.Interior
open scoped Topology ContDiff

namespace Cartan.WeakTraceHomogeneousBounds

variable {dim : ℕ}

theorem classical_mass_height [NeZero dim] (dimension : 2 < dim) (radius lower cap massSq : ℝ)
    (radPos : 0 < radius) (elliptic : 0 < lower) : ∃ height : ℝ, ∀ (center : Space dim)
    (coeff : Space dim → Space dim →L[ℝ] Space dim) (value : Space dim → ℝ),
    (∀ point ∈ closedBall center radius, ContDiffAt ℝ ∞ value point) →
    ContDiffOn ℝ ∞ coeff (ball center radius) →
    (∀ point ∈ ball center radius, ‖coeff point‖ ≤ cap) →
    (∀ point ∈ ball center radius, ∀ vector, lower * ‖vector‖ ^ 2 ≤ inner ℝ (coeff point vector) vector) →
    (∀ point ∈ ball center radius, fieldDivergence (fun loc => coeff loc (gradient value loc)) point = 0) →
    (∫ point in ball center radius, value point ^ 2) ≤ massSq →
    ∀ point ∈ ball center (radius / 2), |value point| ≤ height := by
  let normCap := max 1 (lower⁻¹ * cap)
  let factor := DeGiorgi.CMoser dim * (normCap ^ 2) ^ ((dim : ℝ) / 2) *
    (2 / (2 - 1 : ℝ)) ^ (dim : ℝ) * (radius ^ Module.finrank ℝ (Space dim))⁻¹
  refine ⟨Real.sqrt (factor * massSq), ?_⟩
  intro center coeff value valueReg coeffReg coeffSize coercive eq integralBound
  let operator := fun pos => lower⁻¹ • coeff pos
  have positive := inv_pos.mpr elliptic
  obtain ⟨matrix, matrixCap, matrixAct⟩ := exists_normalizedCoeff (dim := dim) isOpen_ball
    (operator := operator) (le_max_left 1 (lower⁻¹ * cap))
    (fun row col => (EuclideanSpace.proj row (𝕜 := ℝ)).continuous.comp_continuousOn
      ((coeffReg.continuousOn.const_smul lower⁻¹).clm_apply continuousOn_const))
    (fun point member vec => by
      change _ ≤ inner ℝ vec (lower⁻¹ • coeff point vec)
      rw [real_inner_smul_right, real_inner_comm]
      exact (inv_mul_cancel_left₀ elliptic.ne' _).symm.le.trans
        (mul_le_mul_of_nonneg_left (coercive point member vec) positive.le))
    (fun point member vec => by
      change ‖lower⁻¹ • coeff point vec‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg positive.le]
      calc
        _ ≤ lower⁻¹ * (cap * ‖vec‖) := by
          gcongr; exact (coeff point).le_of_opNorm_le (coeffSize point member) _
        _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_right ..)
  let flux := fun point => coeff point (gradient value point)
  have fluxReg (point) (member : point ∈ ball center radius) : ContDiffAt ℝ ∞ flux point :=
    (coeffReg.contDiffAt (isOpen_ball.mem_nhds member)).clm_apply
      (gradient_smoothAt (valueReg _ (ball_subset_closedBall member)))
  have sol := classical_isHomogeneousWeakSolution matrix.1
    (fun point member => (valueReg point member).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (field := fun point => lower⁻¹ • flux point)
    (fun point member => (((fluxReg point member).const_smul lower⁻¹).of_le (by simp)).contDiffWithinAt)
    (fun point member => matrixAct point member _)
    (fun point member => by
      have deriv : fderiv ℝ (fun loc => lower⁻¹ • flux loc) point = _ :=
        (((fluxReg point member).differentiableAt (by simp)).hasFDerivAt.const_smul lower⁻¹).fderiv
      simp only [fieldDivergence, deriv, smul_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.mul_sum]
      change lower⁻¹ * fieldDivergence flux point = 0
      rw [eq point member, mul_zero])
  have solution := DeGiorgi.isHomogeneousWeakSolution_isSolution sol
  have cont : ContinuousOn value (closedBall center radius) := fun point member =>
    (valueReg point member).continuousAt.continuousWithinAt
  have integrableSq := (memLp_on_ball_of_continuousOn_closedBall cont).integrable_sq
  have forSign (field : Space dim → ℝ) (solves : DeGiorgi.IsSolution matrix.1 field)
      (continuousField : ContinuousOn field (ball center radius))
      (int : IntegrableOn (fun point => field point ^ 2) (ball center radius))
      (size : (∫ point in ball center radius, field point ^ 2) ≤ massSq) :
      ∀ point ∈ ball center (radius / 2), field point ≤ Real.sqrt (factor * massSq) := by
    have powerInt : IntegrableOn (fun point => |field point| ^ (2 : ℝ)) (ball center radius) := by
      simpa only [Real.rpow_two, sq_abs] using int
    have aeBound := DeGiorgi.linfty_subsolution_Moser_on_ball (by exact_mod_cast dimension)
      radPos matrix (p₀ := 2) (by norm_num) solves.1 (DeGiorgi.integrableOn_posPart_pow_of_integrableOn_abs_pow
        (by norm_num) (continuousField.aestronglyMeasurable measurableSet_ball) powerInt)
    have posInt := DeGiorgi.posPartIntegral_le_absIntegral (p₀ := 2) (by norm_num)
      (continuousField.aestronglyMeasurable measurableSet_ball) powerInt
    have factorNonneg : 0 ≤ factor := by
      dsimp [factor]; have := DeGiorgi.one_le_C_Moser (d := dim); positivity
    have aeHeight : ∀ᵐ point ∂volume.restrict (ball center (radius / 2)),
        field point ≤ Real.sqrt (factor * massSq) := by
      filter_upwards [aeBound] with point inequality
      rw [matrixCap, ← mul_assoc] at inequality
      change |max (field point) 0| ^ (2 : ℝ) ≤ factor * _ at inequality
      rw [Real.rpow_two, sq_abs] at inequality
      have squared := inequality.trans (mul_le_mul_of_nonneg_left (posInt.trans
        (by simpa only [Real.rpow_two, sq_abs] using size)) factorNonneg)
      exact (le_max_left _ _).trans (Real.le_sqrt_of_sq_le squared)
    have innerCont := continuousField.mono (ball_subset_ball (half_le_self radPos.le))
    have equality := Measure.eqOn_open_of_ae_eq (μ := volume) (aeHeight.mono fun point h => max_eq_right h)
      isOpen_ball (innerCont.sup continuousOn_const) continuousOn_const
    exact fun point member => (le_max_left _ _).trans (equality member).le
  have upper := forSign value solution (cont.mono ball_subset_closedBall) integrableSq integralBound
  have negative := forSign (fun point => -value point) (solution.neg_ball radPos)
    (cont.mono ball_subset_closedBall).neg (by simpa only [IntegrableOn, neg_sq] using integrableSq)
    (by simpa only [neg_sq] using integralBound)
  exact fun point member => abs_le.mpr ⟨neg_le.mp (negative point member), upper point member⟩

end Cartan.WeakTraceHomogeneousBounds
