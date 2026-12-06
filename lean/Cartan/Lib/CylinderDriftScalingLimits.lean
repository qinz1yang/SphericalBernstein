import Cartan.Lib.LevelCylinderGeometry

/-!
Scaling laws of the cylinder drift and weight, and their Gaussian limit
(Proposition 2 of `exposition/Cartan.pdf`, coefficient part).
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.Cylinder

lemma tanh_sub_tanh_eq (s t : ℝ) :
    Real.tanh t - Real.tanh s = Real.sinh (t - s) / (Real.cosh t * Real.cosh s) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  have := Real.cosh_pos t
  have := Real.cosh_pos s
  field_simp

lemma tanh_pos_of_pos' {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)

lemma tanh_lt_tanh' {s t : ℝ} (h : s < t) : Real.tanh s < Real.tanh t := by
  have h1 := tanh_sub_tanh_eq s t
  have h2 : 0 < Real.sinh (t - s) / (Real.cosh t * Real.cosh s) :=
    div_pos (Real.sinh_pos_iff.2 (by linarith)) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
  linarith

theorem drift_strictAntiOn' (dim : ℕ) (hdim : 1 ≤ dim) : StrictAntiOn (drift dim) (Ioi 0) := by
  intro s hs t ht hst
  simp only [mem_Ioi] at hs ht
  have h1 := tanh_pos_of_pos' hs
  have h3 := tanh_lt_tanh' hst
  have hd : (0:ℝ) ≤ (dim:ℝ) - 1 := by
    have : (1:ℝ) ≤ dim := by exact_mod_cast hdim
    linarith
  unfold drift
  have h4 : ((dim:ℝ) - 1) / Real.tanh t ≤ ((dim:ℝ) - 1) / Real.tanh s :=
    div_le_div_of_nonneg_left hd h1 h3.le
  have h5 : (dim + 4 : ℝ) * Real.tanh s < (dim + 4 : ℝ) * Real.tanh t :=
    mul_lt_mul_of_pos_left h3 (by positivity)
  linarith

theorem hasDerivAt_weight' (m : ℕ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (weight (m + 2)) (weight (m + 2) t * drift (m + 2) t) t := by
  have hs := Real.sinh_pos_iff.2 ht
  have hc := Real.cosh_pos t
  have h1 : HasDerivAt (fun x => Real.sinh x ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * Real.sinh t ^ m * Real.cosh t) t := by
    simpa using (Real.hasDerivAt_sinh t).fun_pow (m + 1)
  have h2 : HasDerivAt (fun x => Real.cosh x ^ (m + 6))
      (((m + 6 : ℕ) : ℝ) * Real.cosh t ^ (m + 5) * Real.sinh t) t := by
    simpa using (Real.hasDerivAt_cosh t).fun_pow (m + 6)
  have h3 := h1.div h2 (by positivity)
  have hw : weight (m + 2) = fun x => Real.sinh x ^ (m + 1) / Real.cosh x ^ (m + 6) := by
    funext x
    simp only [weight, show m + 2 - 1 = m + 1 by omega, show m + 2 + 4 = m + 6 by omega]
  rw [hw]
  convert h3 using 1
  unfold drift
  rw [Real.tanh_eq_sinh_div_cosh]
  push_cast
  field_simp
  ring

theorem scalingLaws_succ_succ (m : ℕ) : ScalingLaws (m + 2) (3 / (((m + 2 : ℕ) : ℝ) - 1)) := by
  refine ⟨drift_strictAntiOn' _ (by omega), fun t ht => ?_⟩
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hs3 : (3 / (((m + 2 : ℕ) : ℝ) - 1)) = 3 / ((m:ℝ) + 1) := by push_cast; ring_nf
  rw [hs3]
  set s : ℝ := 3 / ((m:ℝ) + 1) with hs_def
  have hs : 0 < s := by rw [hs_def]; positivity
  have hsinh := Real.sinh_pos_iff.2 ht
  have hcosh := Real.cosh_pos t
  have hsqrt := Real.sqrt_pos.2 hs
  have hsq : Real.sqrt (s + (Real.sqrt s * Real.sinh t) ^ 2) = Real.sqrt s * Real.cosh t := by
    have : s + (Real.sqrt s * Real.sinh t) ^ 2 = (Real.sqrt s * Real.cosh t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.cosh_sq]
      ring
    rw [this]
    exact Real.sqrt_sq (by positivity)
  have hsq' : Real.sqrt ((Real.sqrt s * Real.sinh t) ^ 2 + s) = Real.sqrt s * Real.cosh t := by
    rw [add_comm]; exact hsq
  dsimp only
  refine ⟨hasDerivAt_weight' m t ht, ?_, ?_, ?_, ?_⟩
  · rw [hsq]
    exact (Real.hasDerivAt_sinh t).const_mul _
  · unfold shiftedTime
    rw [hsq']
    have he : (Real.sqrt s * Real.sinh t + Real.sqrt s * Real.cosh t) / 2
        = Real.sqrt s * Real.exp t / 2 := by
      rw [← Real.cosh_add_sinh]; ring
    rw [he, Real.log_div (by positivity) (by norm_num), Real.log_mul hsqrt.ne' (Real.exp_pos t).ne',
      Real.log_exp, Real.log_div (by norm_num) hsqrt.ne']
    ring
  · unfold scaledDrift drift
    rw [hsq, Real.tanh_eq_sinh_div_cosh]
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hc2 := Real.cosh_sq t
    push_cast
    field_simp
    rw [hss, hs_def]
    field_simp
    linear_combination (-((m:ℝ) + 1)) * hc2
  · unfold scaledWeight weight
    rw [if_neg hs.ne']
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 + 4 = m + 6 by omega]
    have hbase : 1 + s / (Real.sqrt s * Real.sinh t) ^ 2 = (Real.cosh t / Real.sinh t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs.le, div_pow, Real.cosh_sq]
      field_simp
    have hx : 0 < Real.cosh t / Real.sinh t := div_pos hcosh hsinh
    have hexp : ((2:ℕ):ℝ) * (-(5 + 3 / s) / 2) = -(((m + 6 : ℕ) : ℝ)) := by
      rw [hs_def]; push_cast; field_simp; ring
    rw [hbase, ← Real.rpow_natCast (Real.cosh t / Real.sinh t) 2, ← Real.rpow_mul hx.le, hexp,
      Real.rpow_neg hx.le, Real.rpow_natCast]
    have h52 : s ^ (5 / 2 : ℝ) = Real.sqrt s ^ 5 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      norm_num
    rw [h52]
    have hs0 : Real.sinh t ≠ 0 := hsinh.ne'
    field_simp
    rw [div_pow]
    field_simp
    ring

theorem scalingLaws_of_two_le (k : ℕ) (hk : 2 ≤ k) : ScalingLaws k (3 / ((k : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  exact scalingLaws_succ_succ m

/-- `log (1 + x) / x`, extended by `1` at the origin. -/
def logRatio : ℝ → ℝ := dslope (fun x => Real.log (1 + x)) 0

lemma logRatio_zero : logRatio 0 = 1 := by
  unfold logRatio
  rw [dslope_same]
  have : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + 0)) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num)
  rw [this.deriv]
  norm_num

lemma logRatio_of_ne {x : ℝ} (hx : x ≠ 0) : logRatio x = Real.log (1 + x) / x := by
  unfold logRatio
  rw [dslope_of_ne _ hx, slope_def_field]
  simp

lemma contDiffAt_logRatio {x : ℝ} (hx : 0 ≤ x) : ContDiffAt ℝ ∞ logRatio x := by
  rcases hx.eq_or_lt with rfl | hpos
  · have ha : AnalyticAt ℝ (fun z : ℝ => Real.log (1 + z)) 0 :=
      (analyticAt_const.add analyticAt_id).log (by norm_num)
    obtain ⟨p, hp⟩ := ha
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have hev : (fun z => Real.log (1 + z) / z) =ᶠ[𝓝 x] logRatio := by
      filter_upwards [isOpen_ne.mem_nhds hpos.ne'] with z hz
      rw [logRatio_of_ne hz]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    exact ((contDiffAt_const.add contDiffAt_id).log (by positivity)).div contDiffAt_id hpos.ne'

theorem gaussianCylinderLimit_holds : GaussianCylinderLimit := by
  show (∀ field ∈ ({shiftedTime, scaledDrift, scaledWeight} : Set (ℝ → ℝ → ℝ)),
      ContDiffOn ℝ ∞ (Function.uncurry field) (Ici 0 ×ˢ Ioi 0)) ∧ _
  refine ⟨?_, ?_⟩
  · intro field hfield
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfield
    rcases hfield with rfl | rfl | rfl
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      simp only [mem_Ici, mem_Ioi] at hp1 hp2
      apply ContDiffAt.contDiffWithinAt
      show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.log ((q.2 + Real.sqrt (q.2 ^ 2 + q.1)) / 2)) p
      have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (q.2 ^ 2 + q.1)) p :=
        ((contDiffAt_snd.pow 2).add contDiffAt_fst).sqrt (by positivity)
      exact ((contDiffAt_snd.add hsq).div_const 2).log (by positivity)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      simp only [mem_Ici, mem_Ioi] at hp1 hp2
      apply ContDiffAt.contDiffWithinAt
      show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (3 - 5 * q.2 ^ 2) / (q.2 * Real.sqrt (q.1 + q.2 ^ 2))) p
      have hsq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (q.1 + q.2 ^ 2)) p :=
        (contDiffAt_fst.add (contDiffAt_snd.pow 2)).sqrt (by positivity)
      exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))).div
        (contDiffAt_snd.mul hsq) (by positivity)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      simp only [mem_Ici, mem_Ioi] at hp1 hp2
      let F : ℝ × ℝ → ℝ := fun q => q.2⁻¹ ^ 5 * Real.exp (-(5 / 2) * Real.log (1 + q.1 / q.2 ^ 2)
        - (3 / 2) * (1 / q.2 ^ 2) * logRatio (q.1 / q.2 ^ 2))
      have hF : ContDiffAt ℝ ∞ F p := by
        have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 / q.2 ^ 2) p :=
          contDiffAt_fst.div (contDiffAt_snd.pow 2) (by positivity)
        have hl : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => logRatio (q.1 / q.2 ^ 2)) p :=
          (contDiffAt_logRatio (by positivity)).comp p hq
        refine ((contDiffAt_snd.inv hp2.ne').pow 5).mul (ContDiffAt.exp ?_)
        refine (contDiffAt_const.mul ((contDiffAt_const.add hq).log (by positivity))).sub ?_
        exact (contDiffAt_const.mul (contDiffAt_const.div (contDiffAt_snd.pow 2) (by positivity))).mul hl
      have heq : ∀ q ∈ (Ici (0:ℝ) ×ˢ Ioi (0:ℝ)), Function.uncurry scaledWeight q = F q := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [mem_Ici, mem_Ioi] at hq1 hq2
        simp only [Function.uncurry, scaledWeight, F]
        rcases hq1.eq_or_lt with h0 | hpos
        · rw [← h0, if_pos rfl]
          simp only [zero_div, add_zero, Real.log_one, mul_zero, zero_sub, logRatio_zero, mul_one]
          congr 2
          field_simp
        · rw [if_neg hpos.ne', logRatio_of_ne (by positivity),
            Real.rpow_def_of_pos (by positivity)]
          congr 2
          field_simp
          ring
      exact (hF.contDiffWithinAt).congr heq (heq p ⟨hp1, hp2⟩)
  · intro radius hr
    refine ⟨?_, ?_, ?_⟩
    · unfold shiftedTime
      rw [add_zero, Real.sqrt_sq hr.le]
      congr 1
      ring
    · unfold scaledDrift
      rw [zero_add, Real.sqrt_sq hr.le]
      field_simp
    · unfold scaledWeight
      rw [if_pos rfl]

end Cartan.Cylinder
