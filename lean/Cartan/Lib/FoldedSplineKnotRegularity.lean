import Cartan.Defs

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSpline

private def residue (knot : ℕ → ℝ) (site : ℝ) (indices : Finset ℕ) : ℝ :=
  if ∃ index ∈ indices, knot index = site then
    ∏ index ∈ indices, (if knot index = site then 1 else (knot index - site)⁻¹) else 0

private theorem residue_insert {knot : ℕ → ℝ} {site : ℝ}
    (simple : ∀ {left right}, knot left = site → knot right = site → left = right)
    (indices : Finset ℕ) {index : ℕ} (fresh : index ∉ indices) :
    residue knot site indices = (knot index - site) * residue knot site (insert index indices) := by
  classical
  by_cases eq : knot index = site
  · have empty : ¬∃ arg ∈ indices, knot arg = site := by
      rintro ⟨arg, ha, he⟩
      exact fresh ((simple he eq) ▸ ha)
    simp [residue, eq, empty]
  · have mem : (∃ arg ∈ insert index indices, knot arg = site) ↔ ∃ arg ∈ indices, knot arg = site := by
      simp [eq]
    simp only [residue, mem, Finset.prod_insert fresh, if_neg eq]
    split_ifs <;> simp [sub_ne_zero.mpr eq]

private theorem residue_singleton (knot : ℕ → ℝ) (site : ℝ) (index : ℕ) :
    residue knot site {index} = (if knot index = site then 1 else 0) := by
  by_cases he : knot index = site <;> simp [residue, he]

private theorem residue_cancel {knot : ℕ → ℝ} {site : ℝ} (mono : Monotone knot)
    (simple : ∀ {left right}, knot left = site → knot right = site → left = right)
    {left right : ℕ} (lt : left < right) (arg : ℝ) :
    arg / (knot right - knot left) * ((knot right - knot left) * residue knot site (Finset.Icc left right)) =
      arg * residue knot site (Finset.Icc left right) := by
  by_cases eq : knot right = knot left
  · have empty : ¬∃ index ∈ Finset.Icc left right, knot index = site := by
      rintro ⟨index, hi, he⟩
      have bounds := Finset.mem_Icc.mp hi
      have hleft : knot left = site := le_antisymm (he ▸ mono bounds.1) (by rw [← eq, ← he]; exact mono bounds.2)
      exact lt.ne (simple hleft (eq.trans hleft))
    simp only [residue, if_neg empty, mul_zero]
  · field_simp [sub_ne_zero.mpr eq]

private def step (base value : ℝ) : ℝ := if base ≤ value then 1 else 0

private theorem step_germ (base site : ℝ) : ∃ value : ℝ, ∀ᶠ arg in 𝓝 site,
    step base arg = value + (if base = site then 1 else 0) * step site arg := by
  rcases lt_trichotomy base site with h | rfl | h
  · exact ⟨1, (eventually_gt_nhds h).mono fun arg ha => by simp [step, h.ne, ha.le]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, (eventually_lt_nhds h).mono fun arg ha => by simp [step, h.ne', ha.not_ge]⟩

private theorem indicator_diff {base top : ℝ} (ord : base ≤ top) (arg : ℝ) :
    (if base ≤ arg ∧ arg < top then (1 : ℝ) else 0) = step base arg - step top arg := by
  unfold step
  split_ifs <;> norm_num <;> grind

private theorem piece_germ {spans : ℕ} {site : ℝ} (mono : Monotone (clampedKnot spans))
    (simple : ∀ {left right}, clampedKnot spans left = site → clampedKnot spans right = site → left = right)
    (degree index : ℕ) : ∃ regular : ℝ → ℝ, ContDiff ℝ 2 regular ∧ ∀ᶠ arg in 𝓝 site,
      splinePiece spans degree index arg = regular arg +
        (clampedKnot spans (index + degree + 1) - clampedKnot spans index) *
          residue (clampedKnot spans) site (Finset.Icc index (index + degree + 1)) *
          (step site arg * (arg - site) ^ degree) := by
  let knot := clampedKnot spans
  induction degree generalizing index with
  | zero =>
    obtain ⟨first, hf⟩ := step_germ (knot index) site
    obtain ⟨last, hl⟩ := step_germ (knot (index + 1)) site
    have hfirst := residue_insert simple {index} (index := index + 1) (by simp)
    have hlast := residue_insert simple {index + 1} (index := index) (by simp)
    have hset : Finset.Icc index (index + 1) = {index, index + 1} := by
      ext arg; simp; omega
    simp only [residue_singleton, Finset.pair_comm (index + 1) index] at hfirst hlast
    refine ⟨fun _ => first - last, contDiff_const, ?_⟩
    filter_upwards [hf, hl] with arg hfa hla
    change (if knot index ≤ arg ∧ arg < knot (index + 1) then (1 : ℝ) else 0) = _
    rw [indicator_diff (mono (Nat.le_succ index)), hfa, hla]
    simp only [Nat.add_zero, hset, pow_zero, mul_one]
    change first + (if knot index = site then 1 else 0) * _ -
      (last + (if knot (index + 1) = site then 1 else 0) * _) = _
    rw [hfirst, hlast]; ring
  | succ degree ih =>
    obtain ⟨left, hleft, hle⟩ := ih index
    obtain ⟨right, hright, hre⟩ := ih (index + 1)
    let final := index + degree + 1
    let firstWeight := fun arg : ℝ => (arg - knot index) / (knot final - knot index)
    let lastWeight := fun arg : ℝ => (knot (final+1) - arg) / (knot (final+1) - knot (index+1))
    refine ⟨fun arg => firstWeight arg * left arg + lastWeight arg * right arg, ?_, ?_⟩
    · dsimp [firstWeight, lastWeight]; fun_prop (disch := assumption)
    have hleftRes : residue knot site (Finset.Icc index final) =
        (knot (final+1) - site) * residue knot site (Finset.Icc index (final+1)) := by
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by dsimp [final]; omega : index ≤ final+1)]
      exact residue_insert simple _ (by simp)
    have hrightRes : residue knot site (Finset.Icc (index+1) (final+1)) =
        (knot index - site) * residue knot site (Finset.Icc index (final+1)) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by dsimp [final]; omega : index ≤ final+1)]
      exact residue_insert simple _ (by simp)
    filter_upwards [hle, hre] with arg ha hb
    rw [splinePiece, ha, hb]
    have ix : index + 1 + degree + 1 = final + 1 := by dsimp [final]; omega
    simp only [ix, show index + (degree + 1) + 1 = final + 1 by dsimp [final]; omega]
    change firstWeight arg * (left arg + (knot final - knot index) * _ * _) +
      lastWeight arg * (right arg + (knot (final+1) - knot (index+1)) * _ * _) = _
    simp only [mul_add, ← mul_assoc]
    rw [show firstWeight arg * (knot final - knot index) * residue knot site (Finset.Icc index final) =
        (arg - knot index) * residue knot site (Finset.Icc index final) by
          rw [mul_assoc]; exact residue_cancel mono simple (by dsimp [final]; omega) _,
      show lastWeight arg * (knot (final+1) - knot (index+1)) * residue knot site (Finset.Icc (index+1) (final+1)) =
        (knot (final+1) - arg) * residue knot site (Finset.Icc (index+1) (final+1)) by
          rw [mul_assoc]; exact residue_cancel mono simple (by dsimp [final]; omega) _,
      hleftRes, hrightRes, pow_succ]
    dsimp only [knot, final, firstWeight, lastWeight]; ring

private def cosineKnot (spans : ℕ) (index : ℕ) : ℝ := (1 - Real.cos (index * Real.pi / spans)) / 2

private theorem cosineKnot_strict {spans : ℕ} (hs : 0 < spans) :
    StrictMonoOn (cosineKnot spans) (Icc 0 spans) := by
  have hp : 0 < (spans : ℝ) := by exact_mod_cast hs
  have mem (index : ℕ) (hi : index ≤ spans) : (index : ℝ) * Real.pi / spans ∈ Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hp).2 ?_⟩
    rw [mul_comm Real.pi]; gcongr
  intro left hl right hr lt
  have h := Real.strictAntiOn_cos (mem left hl.2) (mem right hr.2) (by gcongr)
  dsimp [cosineKnot]; linarith

private theorem clamped_simple {spans : ℕ} (hs : 0 < spans) {site : ℝ} (ht : site ∈ Ioo (0 : ℝ) 1)
    {left right : ℕ} (hl : clampedKnot spans left = site) (hr : clampedKnot spans right = site) : left = right := by
  let clipped := fun index => min spans (index - 13)
  have mem (index : ℕ) : clipped index ∈ Icc 0 spans := ⟨Nat.zero_le _, min_le_left _ _⟩
  change cosineKnot spans (clipped left) = site at hl
  change cosineKnot spans (clipped right) = site at hr
  have he := (cosineKnot_strict hs).injOn (mem left) (mem right) (hl.trans hr.symm)
  have low : clipped left ≠ 0 := by rintro hh; rw [hh] at hl; simp [cosineKnot] at hl; linarith [ht.1]
  have high : clipped left ≠ spans := by
    rintro hh; rw [hh] at hl
    have hn : (spans : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [cosineKnot, mul_div_cancel_left₀ _ hn] at hl
    linarith [ht.2]
  dsimp [clipped] at *; omega

private theorem truncated_power_regular (site : ℝ) : ContDiff ℝ 2 (fun arg => step site arg * (arg-site)^13) := by
  have H : ContDiff ℝ 2 (fun arg : ℝ => ((arg-site)^2 : ℝ) ^ (13 / 2 : ℝ)) :=
    (Real.contDiff_rpow_const_of_le (n := 2) (p := 13/2) (by norm_num)).comp (by fun_prop)
  have eq : (fun arg => step site arg * (arg-site)^13) =
      (fun arg : ℝ => (((arg-site)^2 : ℝ) ^ (13/2 : ℝ) + (arg-site)^13)/2) := by
    funext arg
    have hp : ((arg-site)^2 : ℝ) ^ (13/2 : ℝ) = |arg-site| ^ 13 := by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
    rw [hp]; unfold step
    split_ifs with le
    · rw [abs_of_nonneg (sub_nonneg.2 le)]; ring
    · rw [abs_of_neg (sub_neg.2 (lt_of_not_ge le))]; ring
  rw [eq]; fun_prop (disch := assumption)

theorem basisSpline_contDiffAt {spans : ℕ} (hs : 0 < spans) (index : Fin (spans + 13))
    {site : ℝ} (ht : site ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 (basisSpline index) site := by
  have mono : Monotone (clampedKnot spans) := by
    intro left right le
    apply (cosineKnot_strict hs).monotoneOn (a := min spans (left-13)) (b := min spans (right-13))
      ⟨Nat.zero_le _, min_le_left _ _⟩ ⟨Nat.zero_le _, min_le_left _ _⟩
    omega
  obtain ⟨regular, hr, eq⟩ := piece_germ mono (clamped_simple hs ht) 13 index.val
  refine (hr.contDiffAt.add ((contDiffAt_const (c :=
    (clampedKnot spans (index.val+13+1) - clampedKnot spans index.val) *
      residue (clampedKnot spans) site (Finset.Icc index.val (index.val+13+1)))).mul
        (truncated_power_regular site).contDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [eq, eventually_lt_nhds ht.2] with arg ha hb
  simpa only [basisSpline, if_neg hb.ne] using ha

end Cartan.FoldedSpline
