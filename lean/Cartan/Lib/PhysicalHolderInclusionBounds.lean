import Cartan.Lib.PhysicalHolderJetBounds

noncomputable section

namespace Cartan.PhysicalHolderInclusionBounds

open Set Filter Function PhysicalHolderAmbient PhysicalHolderJetBounds PhysicalDistanceSchauder PhysicalDistanceHomotopy
open scoped NNReal Topology

theorem zero_jet_bound {dim : ℕ} {field : Height dim} {cap : ℝ≥0} (cont : Continuous field)
    (bounded : ∀ p, ‖field p‖ ≤ cap) (holder : HolderWith cap alpha field) : jetBound dim 0 cap field := by
  refine ⟨(contDiff_zero.mpr cont).contDiffOn, ?_, ?_⟩
  · intro j hj p _
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simpa only [norm_iteratedFDeriv_zero] using bounded p
  · intro p _ q _
    rw [iteratedFDeriv_zero_eq_comp, comp_apply, comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    exact holder.dist_le p q

theorem holder_zero_of_sup {dim : ℕ} {field : Height dim} {cap : ℝ≥0} (h : ∀ p, ‖field p‖ ≤ cap) :
    HolderWith (2 * cap) 0 field := by
  intro p q
  simp only [NNReal.coe_zero, ENNReal.rpow_zero, mul_one, edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe]
  exact (norm_sub_le _ _).trans ((add_le_add (h p) (h q)).trans_eq (by simp [two_mul]))

theorem ambient_lipschitz {dim : ℕ} (v : Ambient dim 2) : LipschitzWith ‖v‖₊ (valueMap v) := by
  have bound := jetBound_norm v
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) ((contDiffOn_univ.mp bound.regular).differentiable (by decide))
  intro p
  apply NNReal.coe_le_coe.mp
  simpa only [coe_nnnorm, norm_iteratedFDeriv_one] using bound.bounded 1 (by decide) p (mem_univ _)

theorem lower_jet_bound {dim : ℕ} (v : Ambient dim 2) : jetBound dim 0 (2 * ‖v‖) (valueMap v) := by
  let cap : ℝ≥0 := 2 * ‖v‖₊
  have lecap : ‖v‖₊ ≤ cap := by dsimp [cap]; rw [two_mul]; exact le_add_of_nonneg_right bot_le
  have bnd (p) : ‖valueMap v p‖ ≤ ‖v‖₊ := norm_contDiffHolderSpace_apply_le v p
  have lip := ambient_lipschitz v
  have untilOne : alpha ≤ 1 := NNReal.coe_le_coe.mp (by change (1 / 8 : ℝ) ≤ 1; norm_num)
  have holder := (holder_zero_of_sup bnd).of_le_of_le (lip.holderWith.mono lecap)
    (t := alpha) bot_le untilOne
  change HolderWith (max cap cap) alpha _ at holder
  rw [max_self] at holder
  exact zero_jet_bound lip.continuous (fun p => (bnd p).trans (NNReal.coe_le_coe.mpr lecap)) holder

def lower {dim : ℕ} : Ambient dim 2 →ₗ[ℝ] Ambient dim 0 where
  toFun v := ⟨valueMap v, by
    obtain ⟨w, h, _⟩ := ambient_of_jetBound (lower_jet_bound v)
    rw [← h]
    exact w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_lower_le {dim : ℕ} (v : Ambient dim 2) : ‖lower v‖ ≤ 4 * ‖v‖ := by
  have h := norm_le_jetBound (lower v) (lower_jet_bound v)
  norm_num at h
  linarith

theorem small_sup_small_norm {dim : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ v : Ambient dim 0, (∀ p, ‖valueMap v p‖ ≤ delta) →
      LipschitzWith 2 (valueMap v) → ‖v‖ < epsilon := by
  let modulus (t : ℝ) := 2 * (t + (2 * t) ^ (7 / 8 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ))
  have continuous : Continuous modulus := by dsimp [modulus]; fun_prop (disch := norm_num)
  have atZero : modulus 0 = 0 := by norm_num [modulus, Real.zero_rpow]
  obtain ⟨rad, radPos, near⟩ := Metric.continuousAt_iff.mp (continuous.continuousAt (x := 0)) epsilon positive
  let delta : ℝ≥0 := ⟨rad / 2, (half_pos radPos).le⟩
  have small : modulus delta < epsilon := by
    have h := near (x := (delta : ℝ)) (by change dist (rad / 2) 0 < rad; rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos radPos)]; exact half_lt_self radPos)
    rw [atZero, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  refine ⟨delta, half_pos radPos, ?_⟩
  intro v sup lip
  let beta : ℝ≥0 := ⟨7 / 8, by norm_num⟩
  let factor : ℝ≥0 := (2 * delta) ^ (beta : ℝ) * (2 : ℝ≥0) ^ (alpha : ℝ)
  have interp : HolderWith factor alpha (valueMap v) := by
    have h := (holder_zero_of_sup sup).interpolate lip.holderWith (t₁ := beta) (t₂ := alpha)
      (by apply NNReal.eq; change (7 / 8 : ℝ) + 1 / 8 = 1; norm_num)
    simpa only [zero_mul, one_mul, zero_add, factor] using h
  have jb := zero_jet_bound lip.continuous (cap := delta + factor)
    (fun p => (sup p).trans (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right bot_le)))
    (interp.mono (le_add_of_nonneg_left bot_le))
  have estimate := norm_le_jetBound v jb
  apply lt_of_le_of_lt _ small
  rw [Nat.cast_zero, zero_add, NNReal.coe_add] at estimate
  dsimp only [factor, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat] at estimate
  exact estimate

end Cartan.PhysicalHolderInclusionBounds
