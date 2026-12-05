import Cartan.Lib.ClassicalDivergenceMoser

noncomputable section

open MeasureTheory Metric Filter Set InnerProductSpace
open scoped ContDiff Topology ENNReal

namespace Cartan.DivergenceJets

variable {dim : ℕ}

theorem continuousOn_of_power_bound {domain : Set (Space dim)} {value : Space dim → ℝ}
    {constant exponent : ℝ} (positive : 0 < exponent)
    (bound : ∀ left ∈ domain, ∀ right ∈ domain,
      |value left - value right| ≤ constant * ‖left - right‖ ^ exponent) : ContinuousOn value domain := by
  intro pos member
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have nonneg := positive.le
  have cont : Continuous (fun loc : Space dim => constant * ‖loc - pos‖ ^ exponent) := by fun_prop
  have limit := cont.continuousAt (x := pos) |>.continuousWithinAt (s := domain) |>.tendsto
  simp only [sub_self, norm_zero, Real.zero_rpow positive.ne', mul_zero] at limit
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_nhdsWithin_of_forall
    (fun loc inside => bound loc inside pos member)) limit

set_option maxHeartbeats 1800000 in
theorem homogeneous_holder_halfBall [NeZero dim] (dimension : 2 < dim)
    {cap radius height : ℝ} (capPos : 0 < cap) (radiusPos : 0 < radius) (heightNonneg : 0 ≤ height) :
    ∃ exponent : ℝ, 0 < exponent ∧ exponent < 1 ∧ ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (center : Space dim) (coeff : DeGiorgi.NormalizedEllipticCoeff dim (ball center radius))
        (value : Space dim → ℝ), coeff.1.Λ = cap → DeGiorgi.IsHomogeneousWeakSolution coeff.1 value →
        ContinuousOn value (ball center radius) → (∀ pos ∈ ball center radius, |value pos| ≤ height) →
        ∀ left ∈ ball center (radius / 2), ∀ right ∈ ball center (radius / 2),
          |value left - value right| ≤ constant * ‖left - right‖ ^ exponent := by
  let unit := ball (0 : Space dim) 1
  let half := ball (0 : Space dim) (1 / 2)
  let factor := DeGiorgi.CHolderMoser dim * cap ^ ((dim : ℝ) / (2 * 2)) *
    (2 / (2 - 1 : ℝ)) ^ ((dim : ℝ) / 2)
  let bound := |factor| * (volume.real unit * height ^ 2) ^ (1 / (2 : ℝ))
  let exponent := min (1 / 2 : ℝ) (Real.exp (-(DeGiorgi.CHolderMoser dim * cap ^ (1 / (2 : ℝ)))))
  have expPos : 0 < exponent := lt_min (by norm_num) (Real.exp_pos _)
  have boundNonneg : 0 ≤ bound := by dsimp [bound]; positivity
  refine ⟨exponent, expPos, (min_le_left ..).trans_lt (by norm_num),
    bound * radius⁻¹ ^ exponent, mul_nonneg boundNonneg (Real.rpow_nonneg (inv_nonneg.mpr radiusPos.le) _), ?_⟩
  intro center coeff value capEq solution continuousValue valueBound
  let pull := DeGiorgi.rescaleToUnitBall (x₀ := center) (R := radius) value
  let pulledCoeff := DeGiorgi.rescaleNormalizedCoeffToUnitBall radiusPos coeff
  have capEq' : pulledCoeff.1.Λ = cap := capEq
  have inside {loc : Space dim} (member : loc ∈ unit) : center + radius • loc ∈ ball center radius := by
    change loc ∈ ball (0 : Space dim) 1 at member
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg radiusPos.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp member) radiusPos
  have affineCont : Continuous (fun pos : Space dim => center + radius • pos) := by fun_prop
  have pullContinuous : ContinuousOn pull unit := continuousValue.comp affineCont.continuousOn
    (fun _ member => inside member)
  have pullBound {pos} (member : pos ∈ unit) : |pull pos| ≤ height := valueBound _ (inside member)
  have finVol : volume unit ≠ ⊤ := measure_ball_ne_top
  have powerIntegrable : IntegrableOn (fun pos => |pull pos| ^ (2 : ℝ)) unit := by
    simp only [Real.rpow_two]
    apply Integrable.mono' (integrableOn_const (C := height ^ 2) (hs := finVol))
    · exact (pullContinuous.abs.pow 2).aestronglyMeasurable measurableSet_ball
    · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet unit from measurableSet_ball)] with pos member
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (pullBound member) 2
  have integralBound : (∫ pos in unit, |pull pos| ^ (2 : ℝ)) ≤ volume.real unit * height ^ 2 := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on powerIntegrable (integrableOn_const finVol) measurableSet_ball
    intro pos member
    rw [Real.rpow_two]
    exact pow_le_pow_left₀ (abs_nonneg _) (pullBound member) 2
  obtain ⟨rep, agrees, degree, degreePos, degreeLower, holder⟩ :=
    DeGiorgi.holder_Moser_of_homogeneousWeakSolution (by exact_mod_cast dimension) pulledCoeff
      (p₀ := 2) (by norm_num) (DeGiorgi.rescaleToUnitBall_isHomogeneousWeakSolution radiusPos coeff.1 solution)
      powerIntegrable
  change ∀ left ∈ half, ∀ right ∈ half, |rep left - rep right| ≤
    DeGiorgi.CHolderMoser dim * pulledCoeff.1.Λ ^ ((dim : ℝ) / (2 * 2)) *
    (2 / (2 - 1 : ℝ)) ^ ((dim : ℝ) / 2) * (∫ pos in unit, |pull pos| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
    ‖left - right‖ ^ degree at holder
  rw [capEq'] at holder degreeLower
  have frac : half ⊆ unit := ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1)
  have equal : EqOn rep pull half := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset frac agrees) isOpen_ball
    (continuousOn_of_power_bound degreePos holder) (pullContinuous.mono frac)
  have weakBound : factor * (∫ pos in unit, |pull pos| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ bound := by
    apply mul_le_mul (le_abs_self _) _ (Real.rpow_nonneg (integral_nonneg fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _) _) (abs_nonneg _)
    exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) integralBound (by norm_num)
  have expLower : exponent ≤ degree := (min_le_right ..).trans degreeLower
  have normalized (left : Space dim) (leftMem : left ∈ half) (right : Space dim) (rightMem : right ∈ half) :
      |pull left - pull right| ≤ bound * ‖left - right‖ ^ exponent := by
    by_cases coincide : left = right
    · subst right; simp [Real.zero_rpow expPos.ne']
    have distance : ‖left - right‖ ≤ 1 := (norm_sub_le _ _).trans (by
      have hl := mem_ball_zero_iff.mp leftMem
      have hr := mem_ball_zero_iff.mp rightMem
      linarith)
    rw [← equal leftMem, ← equal rightMem]
    exact (holder left leftMem right rightMem).trans (mul_le_mul weakBound
      (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (sub_ne_zero.mpr coincide)) distance expLower)
      (Real.rpow_nonneg (norm_nonneg _) _) boundNonneg)
  let undo := fun pos : Space dim => radius⁻¹ • (pos - center)
  have undoMem {pos} (member : pos ∈ ball center (radius / 2)) : undo pos ∈ half := by
    rw [mem_ball, dist_eq_norm] at member
    change undo pos ∈ ball (0 : Space dim) (1 / 2)
    rw [mem_ball_zero_iff, show undo pos = radius⁻¹ • (pos - center) by rfl,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr radiusPos.le), inv_mul_lt_iff₀ radiusPos]
    linarith
  intro left leftMem right rightMem
  have result := normalized _ (undoMem leftMem) _ (undoMem rightMem)
  have pullUndo (pos : Space dim) : pull (undo pos) = value pos := by
    simp [pull, undo, DeGiorgi.rescaleToUnitBall, smul_smul, radiusPos.ne', add_sub_cancel]
  rw [pullUndo, pullUndo] at result
  calc
    _ ≤ bound * ‖undo left - undo right‖ ^ exponent := result
    _ = _ := by
      rw [show undo left - undo right = radius⁻¹ • (left - right) by simp [undo, ← smul_sub]]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr radiusPos.le),
        Real.mul_rpow (inv_nonneg.mpr radiusPos.le) (norm_nonneg _)]
      exact (mul_assoc _ _ _).symm

end Cartan.DivergenceJets
