import Cartan.Spec.coercive_form_riesz_test_sequence
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecificLimits.Basic

namespace Cartan.Proof

open Filter Cartan.PhysicalHessianEnergyCore

private theorem tendsto_of_sq_sub_le {values control : ℕ → ℝ} {target : ℝ}
    (hcontrol : Tendsto control atTop (nhds 0))
    (hbound : ∀ index, (values index - target) ^ 2 ≤ control index) :
    Tendsto values atTop (nhds target) := by
  refine Metric.tendsto_nhds.mpr fun tolerance htol => ?_
  filter_upwards [hcontrol.eventually_lt_const (sq_pos_of_pos htol)] with index hindex
  rw [Real.dist_eq]
  have hsq := (hbound index).trans_lt hindex
  by_contra! habs
  have : tolerance ^ 2 ≤ |values index - target| ^ 2 := by gcongr
  rw [sq_abs] at this
  exact (not_le_of_gt hsq) this

theorem coercive_form_riesz_test_sequence : Cartan.Spec.coercive_form_riesz_test_sequence := by
  classical
  intro Space _ _ energy form load henergy symmetric hcomparison hload
  obtain ⟨lower, upper, hlower, hupper, hcomparison⟩ := hcomparison
  obtain ⟨bound, hbound, hload⟩ := hload
  have hdiag (field : Space) : 0 ≤ form field field :=
    (mul_nonneg hlower.le (henergy field)).trans (hcomparison field).1
  let objective (field : Space) := form field field - 2 * load field
  have hlowerObjective (field : Space) : -(bound / lower) ≤ objective field := by
    have hscaled : energy field ≤ form field field / lower :=
      (le_div_iff₀ hlower).2 (by simpa [mul_comm] using (hcomparison field).1)
    have hsq : (load field) ^ 2 ≤ (bound / lower) * form field field := by
      calc
        (load field) ^ 2 ≤ bound * energy field := hload field
        _ ≤ bound * (form field field / lower) := mul_le_mul_of_nonneg_left hscaled hbound
        _ = (bound / lower) * form field field := by ring
    have hyoung := two_mul_le_add_of_sq_le_mul (div_nonneg hbound hlower.le) (hdiag field) hsq
    dsimp [objective]
    linarith
  let infimum := sInf (Set.range objective)
  have hbelow : BddBelow (Set.range objective) := by
    refine ⟨-(bound / lower), ?_⟩
    rintro _ ⟨field, rfl⟩
    exact hlowerObjective field
  have hmin (field : Space) : infimum ≤ objective field :=
    csInf_le hbelow (Set.mem_range_self field)
  let err (index : ℕ) : ℝ := 1 / ((index : ℝ) + 1)
  have herr : Tendsto err atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hexists (index : ℕ) : ∃ field, objective field < infimum + err index := by
    have hpos : 0 < err index := by dsimp [err]; positivity
    obtain ⟨_, ⟨field, rfl⟩, hfield⟩ := exists_lt_of_csInf_lt (Set.range_nonempty objective)
      (lt_add_of_pos_right infimum hpos)
    exact ⟨field, hfield⟩
  choose sequence hsequence using hexists
  have hmid (first second : Space) :
      form (first - second) (first - second) =
        2 * objective first + 2 * objective second -
          4 * objective ((1 / 2 : ℝ) • (first + second)) := by
    simp only [objective, map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, smul_eq_mul, symmetric second first]
    ring
  have hpair (test : Space) : Tendsto (fun index => form (sequence index) test) atTop
      (nhds (load test)) := by
    apply tendsto_of_sq_sub_le (control := fun index => form test test * err index)
    · simpa using herr.const_mul (form test test)
    intro index
    have hquadratic (scalar : ℝ) :
        0 ≤ form test test * (scalar * scalar) +
          (2 * (form (sequence index) test - load test)) * scalar +
            (objective (sequence index) - infimum) := by
      have h := hmin (sequence index + scalar • test)
      simp only [objective, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, symmetric test (sequence index)] at h
      dsimp [objective]
      linarith only [h]
    have hdisc := discrim_le_zero hquadratic
    unfold discrim at hdisc
    have herrbound := mul_le_mul_of_nonneg_left (show objective (sequence index) - infimum ≤
      err index by linarith only [(hsequence index).le]) (hdiag test)
    linarith only [hdisc, herrbound]
  refine ⟨sequence, ?_, hpair, ?_⟩
  · intro tolerance htol
    obtain ⟨start, hstart⟩ := eventually_atTop.mp (herr.eventually_lt_const
      (show 0 < lower * tolerance / 4 by positivity))
    refine ⟨start, fun first hfirst second hsecond => ?_⟩
    have hmidBound := hmin ((1 / 2 : ℝ) • (sequence first + sequence second))
    have hlow := (hcomparison (sequence first - sequence second)).1
    have hdist : lower * energy (sequence first - sequence second) < lower * tolerance := by
      linarith only [hmidBound, hlow, hmid (sequence first) (sequence second),
        hsequence first, hsequence second, hstart first hfirst, hstart second hsecond]
    exact lt_of_mul_lt_mul_left hdist hlower.le
  · intro value hlimit test
    have htest (field : Space) : (form field test) ^ 2 ≤ form test test * form field field := by
      have hquadratic (scalar : ℝ) :
          0 ≤ form test test * (scalar * scalar) + (2 * form field test) * scalar +
            form field field := by
        have h := hdiag (field + scalar • test)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          symmetric test field] at h
        linarith only [h]
      have hdisc := discrim_le_zero hquadratic
      unfold discrim at hdisc
      linarith only [hdisc]
    have hvalue : Tendsto (fun index => form (sequence index) test) atTop (nhds (form value test)) := by
      apply tendsto_of_sq_sub_le (control := fun index =>
        (form test test * upper) * energy (sequence index - value))
      · simpa using hlimit.const_mul (form test test * upper)
      intro index
      rw [← LinearMap.sub_apply, ← map_sub]
      calc
        (form (sequence index - value) test) ^ 2 ≤
            form test test * form (sequence index - value) (sequence index - value) := htest _
        _ ≤ form test test * (upper * energy (sequence index - value)) :=
          mul_le_mul_of_nonneg_left (hcomparison _).2 (hdiag test)
        _ = _ := (mul_assoc _ _ _).symm
    exact tendsto_nhds_unique hvalue (hpair test)

end Cartan.Proof
