import Cartan.Lib.BindingGateMatrixDisk
import Cartan.Lib.FrozenGradientSystem
import Cartan.Lib.PositiveQuadraticCurvature
import Cartan.Lib.SlopeJetPartialRegularity

noncomputable section

open Set Metric Function InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace Cartan.BindingDiskEllipticCoefficients

open BindingGateMatrixDisk DivergenceJets

private theorem block_pos {matrix : Vec 5} {value : ℝ} (matrixBound : ‖matrix‖ ≤ 1 / 4)
    (valueBound : |value| ≤ 1 / 2) : 0 < 1 - ‖matrix‖ ^ 2 - value ^ 2 := by
  have matrixSq := sq_le_sq₀ (norm_nonneg matrix) (by norm_num : (0 : ℝ) ≤ 1 / 4) |>.mpr matrixBound
  have valueSq := sq_le_sq₀ (abs_nonneg value) (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mpr valueBound
  rw [sq_abs] at valueSq
  linarith

private theorem density_pos {matrix : Vec 5} {value : ℝ} (matrixBound : ‖matrix‖ ≤ 1 / 4)
    (valueBound : |value| ≤ 1 / 2) (slope : Vec 5) :
    0 < 1 + ‖slope‖ ^ 2 - (value - ⟪matrix, slope⟫_ℝ) ^ 2 := by
  have innerBound := (abs_real_inner_le_norm matrix slope).trans (mul_le_mul_of_nonneg_right matrixBound (norm_nonneg _))
  have magnitude := (abs_sub _ _).trans (add_le_add valueBound innerBound)
  have squared := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 1 / 2 + 1 / 4 * ‖slope‖)).mpr magnitude
  rw [sq_abs] at squared
  nlinarith only [squared, sq_nonneg (‖slope‖ - 1), sq_nonneg ‖slope‖]

private theorem area_smooth (dim : ℕ) {jet : Jet 5} (matrixBound : ‖jet.1‖ ≤ 1 / 4)
    (valueBound : |jet.2.1| ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (fun loc : Jet 5 => areaDensity dim loc.1 loc.2.1 loc.2.2) jet := by
  have matrixReg : ContDiffAt ℝ ∞ (fun loc : Jet 5 => loc.1) jet := contDiffAt_fst
  have heightReg : ContDiffAt ℝ ∞ (fun loc : Jet 5 => loc.2.1) jet := by fun_prop
  have slopeReg : ContDiffAt ℝ ∞ (fun loc : Jet 5 => loc.2.2) jet := by fun_prop
  unfold areaDensity volumeWeight
  apply ContDiffAt.mul
  · apply ContDiffAt.pow
    apply ContDiffAt.sqrt (f := fun loc : Jet 5 => 1 - ‖loc.1‖ ^ 2 - loc.2.1 ^ 2) _ (block_pos matrixBound valueBound).ne'
    exact (contDiffAt_const.sub (matrixReg.norm_sq ℝ)).sub (heightReg.pow 2)
  · apply ContDiffAt.sqrt (f := fun loc : Jet 5 => 1 + ‖loc.2.2‖ ^ 2 - (loc.2.1 - ⟪loc.1, loc.2.2⟫_ℝ) ^ 2) _
      (density_pos matrixBound valueBound jet.2.2).ne'
    exact (contDiffAt_const.add (slopeReg.norm_sq ℝ)).sub ((heightReg.sub (matrixReg.inner ℝ slopeReg)).pow 2)

private theorem cap_smooth {dim : ℕ} (axis : Vec dim) {matrix : Vec 5} {value : ℝ}
    (matrixBound : ‖matrix‖ ≤ 1 / 4) (valueBound : |value| ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (uncurry (cap axis)) (matrix, value) := by
  let append := fun pair : Vec 5 × ℝ => Round.appendReal pair.1 pair.2
  have appSmooth : ContDiff ℝ ∞ append := by
    apply (contDiff_piLp 2).mpr
    intro index
    refine Fin.lastCases ?_ (fun slot => ?_) index
    · simpa only [append, Round.appendReal, PiLp.toLp_apply, Fin.snoc_last] using
        (contDiff_snd : ContDiff ℝ ∞ (@Prod.snd (Vec 5) ℝ))
    · simp only [append, Round.appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]
      fun_prop
  have appendSq : ‖append (matrix, value)‖ ^ 2 = ‖matrix‖ ^ 2 + value ^ 2 := by
    simp only [append, EuclideanSpace.norm_sq_eq, Round.appendReal, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
  have axialPos : 0 < 1 - ‖append (matrix, value)‖ ^ 2 := by rw [appendSq]; linarith [block_pos matrixBound valueBound]
  have root : ContDiffAt ℝ ∞ (fun pair => Real.sqrt (1 - ‖append pair‖ ^ 2)) (matrix, value) :=
    (contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp appSmooth).contDiffAt).sqrt axialPos.ne'
  exact (Cylinder.joinCLM dim 6).contDiff.contDiffAt.comp (matrix, value)
    ((root.smul contDiffAt_const).prodMk appSmooth.contDiffAt) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun pair => (Cylinder.joinCLM_apply _ _).symm)

theorem regular {dim : ℕ} {force : Vec (dim + 6) → ℝ} (forceSmooth : ContDiff ℝ ∞ force)
    (axis : Vec dim) (scale : ℝ) {jet : Jet 5} (matrixBound : ‖jet.1‖ ≤ 1 / 4)
    (valueBound : |jet.2.1| ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (fun place : ℝ × Jet 5 => flux dim place.2) (scale, jet) ∧
    ContDiffAt ℝ ∞ (uncurry (source force axis)) (scale, jet) := by
  have area := area_smooth dim matrixBound valueBound
  have fluxReg : ContDiffAt ℝ ∞ (flux dim) jet := by
    apply (toDual ℝ (Space 5)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp jet
    apply ContDiffAt.fderiv (n := ∞) (f := fun (loc : Jet 5) slope => areaDensity dim loc.1 loc.2.1 slope)
    · exact ContDiffAt.comp (g := fun loc : Jet 5 => areaDensity dim loc.1 loc.2.1 loc.2.2)
        (f := fun pair : Jet 5 × Vec 5 => (pair.1.1, pair.1.2.1, pair.2)) (jet, jet.2.2) area (by fun_prop)
    · fun_prop
    · simp
  have heightReg : ContDiffAt ℝ ∞ (SlopeJetPartialRegularity.heightDerivative
      (fun loc : Jet 5 => areaDensity dim loc.1 loc.2.1 loc.2.2)) jet := by
    have linear : ContDiffAt ℝ ∞ (fun loc : Jet 5 => fderiv ℝ (fun amount => areaDensity dim loc.1 amount loc.2.2) loc.2.1) jet := by
      apply ContDiffAt.fderiv (n := ∞) (f := fun (loc : Jet 5) amount => areaDensity dim loc.1 amount loc.2.2)
      · exact ContDiffAt.comp (g := fun loc : Jet 5 => areaDensity dim loc.1 loc.2.1 loc.2.2)
          (f := fun pair : Jet 5 × ℝ => (pair.1.1, pair.2, pair.1.2.2)) (jet, jet.2.1) area (by fun_prop)
      · fun_prop
      · simp
    exact linear.clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have weight : ContDiffAt ℝ ∞ (fun loc : Jet 5 => volumeWeight dim loc.1 loc.2.1) jet := by
    unfold volumeWeight
    apply ContDiffAt.pow
    apply ContDiffAt.sqrt (f := fun loc : Jet 5 => 1 - ‖loc.1‖ ^ 2 - loc.2.1 ^ 2) _ (block_pos matrixBound valueBound).ne'
    exact (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).sub ((contDiffAt_fst.comp jet contDiffAt_snd).pow 2)
  have capReg := (cap_smooth axis matrixBound valueBound).comp (f := fun loc : Jet 5 => (loc.1, loc.2.1)) jet (by fun_prop)
  have productReg : ContDiffAt ℝ ∞ (fun place : ℝ × Jet 5 => place.1 * volumeWeight dim place.2.1 place.2.2.1 *
      force (cap axis place.2.1 place.2.2.1)) (scale, jet) :=
    (contDiffAt_fst.mul (weight.comp (f := Prod.snd) (scale, jet) contDiffAt_snd)).mul
      ((forceSmooth.contDiffAt.comp jet capReg).comp (f := Prod.snd) (scale, jet) contDiffAt_snd)
  exact ⟨fluxReg.comp (g := flux dim) (f := Prod.snd) (scale, jet) contDiffAt_snd,
    (heightReg.comp (f := Prod.snd) (scale, jet) contDiffAt_snd).add productReg⟩

theorem principal {dim : ℕ} {jet : Jet 5} (matrixBound : ‖jet.1‖ ≤ 1 / 4)
    (valueBound : |jet.2.1| ≤ 1 / 2) :
    (∀ left right, ⟪slopeDerivative (flux dim) jet left, right⟫_ℝ =
      ⟪left, slopeDerivative (flux dim) jet right⟫_ℝ) ∧
    ∀ direction ≠ 0, 0 < ⟪slopeDerivative (flux dim) jet direction, direction⟫_ℝ := by
  let matrix := jet.1
  let value := jet.2.1
  let slope := jet.2.2
  let area := areaDensity dim matrix value
  have smooth (other : Vec 5) : ContDiffAt ℝ 2 area other :=
    ((area_smooth dim (jet := (matrix, value, other)) matrixBound valueBound).comp
      (f := fun vec : Vec 5 => (matrix, value, vec)) other (by fun_prop)).of_le (by simp)
  constructor
  · intro left right
    exact (FrozenGradientSystem.gradient_symmetric (smooth slope) left right).trans (real_inner_comm left _)
  intro direction nonzero
  let leading := ‖direction‖ ^ 2 - ⟪matrix, direction⟫_ℝ ^ 2
  let constant := 1 + ‖slope‖ ^ 2 - (value - ⟪matrix, slope⟫_ℝ) ^ 2
  let mixed := 2 * (⟪slope, direction⟫_ℝ + (value - ⟪matrix, slope⟫_ℝ) * ⟪matrix, direction⟫_ℝ)
  have leadingPos : 0 < leading := by
    have bound := (abs_real_inner_le_norm matrix direction).trans (mul_le_mul_of_nonneg_right matrixBound (norm_nonneg _))
    have strict : |⟪matrix, direction⟫_ℝ| < ‖direction‖ := bound.trans_lt (by linarith [norm_pos_iff.mpr nonzero])
    have sqLt := (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr strict
    simpa [leading, sub_pos, sq_abs] using sqLt
  have quadratic (time : ℝ) : 1 + ‖slope + time • direction‖ ^ 2 -
      (value - ⟪matrix, slope + time • direction⟫_ℝ) ^ 2 = constant + mixed * time + leading * time ^ 2 := by
    simp only [norm_add_sq_real, inner_add_right, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [constant, mixed, leading]
    ring
  have good (time : ℝ) : 0 < constant + mixed * time + leading * time ^ 2 :=
    (quadratic time) ▸ density_pos matrixBound valueBound (slope + time • direction)
  have line : (fun time : ℝ => area (slope + time • direction)) = fun time =>
      volumeWeight dim matrix value * Real.sqrt (constant + mixed * time + leading * time ^ 2) := by
    funext time
    exact congrArg (fun arg => volumeWeight dim matrix value * Real.sqrt arg) (quadratic time)
  rw [real_inner_comm]
  change 0 < ⟪direction, fderiv ℝ (gradient area) slope direction⟫_ℝ
  rw [← SlopeJetPartialRegularity.deriv_twice_line smooth, line, deriv_const_mul_field', deriv_const_mul_field]
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr (block_pos matrixBound valueBound)) _)
    (PositiveQuadraticCurvature.sqrt_second_pos constant mixed leading leadingPos good)

end Cartan.BindingDiskEllipticCoefficients
