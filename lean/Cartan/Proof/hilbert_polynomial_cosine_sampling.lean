import Cartan.Spec.hilbert_polynomial_cosine_sampling

noncomputable section

open Polynomial

namespace Cartan.Proof

private def circlePoint (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma circlePoint_add (s t : ℝ) :
    circlePoint (s + t) = circlePoint s * circlePoint t := by
  simp [circlePoint, add_mul, Complex.exp_add]

private lemma circlePoint_mul_nat (t : ℝ) (n : ℕ) :
    circlePoint ((n : ℝ) * t) = circlePoint t ^ n := by
  simp [circlePoint, mul_assoc, Complex.exp_nat_mul]

private lemma circlePoint_ne_zero (t : ℝ) : circlePoint t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma circlePoint_injOn (a : ℝ) :
    Set.InjOn circlePoint (Set.Ioo a (a + 2 * Real.pi)) := by
  intro s hs t ht heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hst : s = t + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hn
  have hsmall : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlarge : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hpos : 0 < 2 * Real.pi := by positivity
  have hn₁ : (-1 : ℝ) < n := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos.le]
  have hn₂ : (n : ℝ) < 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hpos.le]
  have hn₁' : (-1 : ℤ) < n := by exact_mod_cast hn₁
  have hn₂' : n < (1 : ℤ) := by exact_mod_cast hn₂
  have hn₀ : n = 0 := by omega
  simpa [hn₀] using hst

private lemma circlePoint_mul_cos (s t : ℝ) :
    circlePoint s * (Real.cos t : ℂ) = (circlePoint (s + t) + circlePoint (s - t)) / 2 := by
  have hcos : (Real.cos t : ℂ) = (circlePoint t + circlePoint (-t)) / 2 := by
    rw [Complex.ofReal_cos]
    simp [Complex.cos, circlePoint, neg_mul]
  rw [hcos, ← mul_div_assoc, mul_add, circlePoint_add, sub_eq_add_neg, circlePoint_add]

private def liftedPoly {degree : ℕ} (coeff : Fin (degree + 1) → ℝ) : ℂ[X] :=
  ∑ index, C (coeff index : ℂ) * X ^ (degree - (index : ℕ)) *
    ((X ^ 2 + 1) * C (2⁻¹ : ℂ)) ^ (index : ℕ)

private lemma liftedPoly_degree {degree : ℕ} (coeff : Fin (degree + 1) → ℝ) :
    (liftedPoly coeff).natDegree ≤ 2 * degree := by
  have hquad : (((X : ℂ[X]) ^ 2 + 1) * C (2⁻¹ : ℂ)).natDegree ≤ 2 := by
    apply natDegree_mul_le_of_le (n := 0) _ (by simp)
    exact (natDegree_add_le _ _).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro index _
  have hi : (index : ℕ) ≤ degree := Nat.le_of_lt_succ index.isLt
  have hleft : (C (coeff index : ℂ) * X ^ (degree - (index : ℕ))).natDegree ≤
      degree - (index : ℕ) := by
    simpa using (natDegree_mul_le (p := C (coeff index : ℂ))
      (q := X ^ (degree - (index : ℕ))))
  exact (natDegree_mul_le_of_le hleft (natDegree_pow_le_of_le (index : ℕ) hquad)).trans
    (by omega)

private lemma liftedPoly_eval {degree : ℕ} (coeff : Fin (degree + 1) → ℝ) (t : ℝ) :
    (liftedPoly coeff).eval (circlePoint t) = circlePoint t ^ degree *
      ((∑ index : Fin (degree + 1), (Real.cos t) ^ (index : ℕ) * coeff index : ℝ) : ℂ) := by
  have hquad : (circlePoint t ^ 2 + 1) * (2⁻¹ : ℂ) = circlePoint t * (Real.cos t : ℂ) := by
    rw [circlePoint_mul_cos, sub_self, ← two_mul t]
    have hdouble := circlePoint_mul_nat t 2
    norm_num at hdouble
    rw [hdouble]
    simp [circlePoint, div_eq_mul_inv]
  simp only [liftedPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X,
    eval_one, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.mul_sum, hquad]
  apply Finset.sum_congr rfl
  intro index _
  rw [mul_pow]
  have hpow := pow_add (circlePoint t) (degree - (index : ℕ)) (index : ℕ)
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ index.isLt)] at hpow
  rw [hpow]
  ring

private def liftedComparator (degree : ℕ) (a amplitude : ℝ) : ℂ[X] :=
  C ((amplitude : ℂ) / 2) *
    (C (circlePoint (-((degree : ℝ) * a))) * X ^ (2 * degree) +
      C (circlePoint ((degree : ℝ) * a)))

private lemma liftedComparator_degree (degree : ℕ) (a amplitude : ℝ) :
    (liftedComparator degree a amplitude).natDegree ≤ 2 * degree := by
  have hinner : (C (circlePoint (-((degree : ℝ) * a))) * (X : ℂ[X]) ^ (2 * degree)).natDegree
      ≤ 2 * degree := by exact (natDegree_mul_le).trans (by simp)
  exact natDegree_mul_le.trans (by
    rw [natDegree_C, zero_add]
    exact (natDegree_add_le _ _).trans (by simpa using hinner))

private lemma liftedComparator_eval (degree : ℕ) (a amplitude t : ℝ) :
    (liftedComparator degree a amplitude).eval (circlePoint t) = circlePoint t ^ degree *
      ((amplitude * Real.cos ((degree : ℝ) * (t - a)) : ℝ) : ℂ) := by
  have hsum : (degree : ℝ) * t + (degree : ℝ) * (t - a) =
      -((degree : ℝ) * a) + (((2 * degree : ℕ) : ℝ) * t) := by push_cast; ring
  have hdiff : (degree : ℝ) * t - (degree : ℝ) * (t - a) = (degree : ℝ) * a := by ring
  simp only [liftedComparator, eval_mul, eval_C, eval_add, eval_pow, eval_X, Complex.ofReal_mul]
  rw [← circlePoint_mul_nat t degree, mul_left_comm, circlePoint_mul_cos, hsum, hdiff,
    circlePoint_add]
  simp only [circlePoint_mul_nat]
  ring

private lemma zero_between_of_mul_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) : ∃ z ∈ Set.Ioo a b, f z = 0 := by
  have ha : f a ≠ 0 := by intro hz; simp [hz] at hsign
  have hb : f b ≠ 0 := by intro hz; simp [hz] at hsign
  have himage : 0 ∈ f '' Set.Icc a b := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨hneg.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨by nlinarith, hpos.le⟩
  obtain ⟨z, hz, hz₀⟩ := himage
  exact ⟨z, ⟨lt_of_le_of_ne hz.1 (by rintro rfl; exact ha hz₀),
    lt_of_le_of_ne hz.2 (by rintro rfl; exact hb hz₀)⟩, hz₀⟩

private lemma too_many_zeros {f : ℝ → ℝ} {poly : ℂ[X]} {degree : ℕ} {a : ℝ}
    (heval : ∀ t, poly.eval (circlePoint t) = circlePoint t ^ degree * (f t : ℂ))
    (hdegree : poly.natDegree ≤ 2 * degree) (hf : Continuous f)
    (ends : ℕ → ℝ) (hmono : StrictMono ends) (hfirst : ends 0 = a)
    (hlast : ends (2 * degree + 2) = a + 2 * Real.pi)
    (hsigns : ∀ j, (-1 : ℝ) ^ j * f (ends j) < 0) : False := by
  classical
  let count := 2 * degree + 2
  have hpoly : poly ≠ 0 := by
    intro hz
    have hk := heval (ends 0)
    rw [hz, eval_zero, zero_eq_mul] at hk
    have hneg : f (ends 0) < 0 := by simpa using hsigns 0
    exact hk.elim (pow_ne_zero _ (circlePoint_ne_zero _) ·)
      (fun h => hneg.ne (Complex.ofReal_eq_zero.mp h))
  have hinter (j : Fin count) : ∃ z ∈ Set.Ioo (ends j) (ends ((j : ℕ) + 1)), f z = 0 := by
    apply zero_between_of_mul_neg hf (hmono (Nat.lt_succ_self _))
    have hmul := mul_pos_of_neg_of_neg (hsigns j) (hsigns ((j : ℕ) + 1))
    rw [pow_succ] at hmul
    have hsignsq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    nlinarith only [hmul, congrArg (fun r : ℝ => r * f (ends j) * f (ends ((j : ℕ) + 1))) hsignsq]
  choose roots hroots hzero using hinter
  have hmem (j : Fin count) : roots j ∈ Set.Ioo a (a + 2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · rw [← hfirst]
      exact (hmono.monotone (Nat.zero_le _)).trans_lt (hroots j).1
    · rw [← hlast]
      exact (hroots j).2.trans_le (hmono.monotone (Nat.succ_le_of_lt j.isLt))
  have hstrict : StrictMono roots := by
    intro i j hij
    exact (hroots i).2.trans ((hmono.monotone (Nat.succ_le_of_lt hij)).trans_lt (hroots j).1)
  let rootMap (j : Fin count) : poly.roots.toFinset :=
    ⟨circlePoint (roots j), by
      rw [Multiset.mem_toFinset, mem_roots hpoly, IsRoot, heval, hzero j]
      simp⟩
  have hinj : Function.Injective rootMap := by
    intro i j hij
    exact hstrict.injective (circlePoint_injOn a (hmem i) (hmem j) (congrArg Subtype.val hij))
  have hc := Fintype.card_le_of_injective rootMap hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  have ht := Multiset.toFinset_card_le poly.roots
  have hr := card_roots' poly
  dsimp [count] at hc
  omega

private def cosineSum {degree : ℕ} (coeff : Fin (degree + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ index : Fin (degree + 1), Real.cos t ^ (index : ℕ) * coeff index

private lemma cosineSum_lower_of_ordered {degree : ℕ} (hdegree : 0 < degree)
    (coeff : Fin (degree + 1) → ℝ) {maximum start sample : ℝ}
    (hmax : 0 < maximum) (hbound : ∀ t, |cosineSum coeff t| ≤ maximum)
    (hstart : cosineSum coeff start = maximum) (horder : start ≤ sample)
    (hclose : (degree : ℝ) * (sample - start) < Real.pi / 2) :
    maximum * Real.cos ((degree : ℝ) * (sample - start)) ≤ cosineSum coeff sample := by
  rcases horder.eq_or_lt with rfl | horder
  · simp [hstart]
  by_contra! hbad
  have hdeg : 0 < (degree : ℝ) := by exact_mod_cast hdegree
  let offset := (degree : ℝ) * (sample - start)
  have hoffset : 0 ≤ offset := mul_nonneg hdeg.le (sub_nonneg.mpr horder.le)
  have hcontinuous : Continuous (fun δ : ℝ => maximum * Real.cos (offset + δ)) := by fun_prop
  have hnear : ∀ᶠ δ in nhds (0 : ℝ),
      cosineSum coeff sample < maximum * Real.cos (offset + δ) :=
    (isOpen_lt continuous_const hcontinuous).mem_nhds (by simpa [offset] using hbad)
  obtain ⟨radius, hradius, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨delta, hdelta₀, hdelta⟩ := exists_between
    (lt_min hradius (show 0 < Real.pi / 2 - offset by dsimp [offset]; linarith))
  have hδsample : offset + delta < Real.pi / 2 := by linarith [lt_of_lt_of_le hdelta (min_le_right _ _)]
  have hδπ : delta < Real.pi / 2 := by linarith
  have hcosδ : 0 < Real.cos delta := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδπ⟩
  have hcosδlt : Real.cos delta < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ (0 : ℝ) by norm_num)
      (by linarith [Real.pi_pos] : delta ≤ Real.pi) hdelta₀
  have hδdist : dist delta (0 : ℝ) < radius := by
    simpa [Real.dist_eq, abs_of_pos hdelta₀] using lt_of_lt_of_le hdelta (min_le_left _ _)
  have hsample' := hnear hδdist
  obtain ⟨amplitude, hamp, hamplt⟩ := exists_between
    (show maximum < maximum / Real.cos delta by
      apply (lt_div_iff₀ hcosδ).mpr
      simpa using (mul_lt_mul_of_pos_left hcosδlt hmax))
  let left := start - delta / (degree : ℝ)
  let grid (j : ℕ) := left + (j : ℝ) * Real.pi / (degree : ℝ)
  let diff (t : ℝ) := cosineSum coeff t - amplitude * Real.cos ((degree : ℝ) * (t - left))
  have hf : Continuous diff := by unfold diff cosineSum; fun_prop
  have hleft₀ : left < start := sub_lt_self _ (div_pos hdelta₀ hdeg)
  have hphase : (degree : ℝ) * (start - left) = delta := by
    dsimp [left]
    field_simp
    ring
  have hphase' : (degree : ℝ) * (sample - left) = offset + delta := by
    dsimp [offset]
    linarith only [hphase, show (degree : ℝ) * (sample - left) =
      (degree : ℝ) * (sample - start) + (degree : ℝ) * (start - left) by ring]
  have hgridphase (j : ℕ) : (degree : ℝ) * (grid j - left) = (j : ℝ) * Real.pi := by
    dsimp [grid]
    field_simp
    ring
  have hsample_grid : sample < grid 1 := by
    by_contra! h
    have hphases := mul_le_mul_of_nonneg_left (sub_le_sub_right h left) hdeg.le
    rw [hgridphase, hphase'] at hphases
    norm_num at hphases
    linarith [Real.pi_pos]
  have hgrid_mono : StrictMono grid := by
    intro i j hij
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    exact add_lt_add_right
      ((div_lt_div_iff_of_pos_right hdeg).mpr (mul_lt_mul_of_pos_right hij' Real.pi_pos)) _
  have hgrid_sign (j : ℕ) : (-1 : ℝ) ^ j * diff (grid j) < 0 := by
    have hb := abs_le.mp (hbound (grid j))
    dsimp [diff]
    rw [hgridphase, Real.cos_nat_mul_pi]
    rcases neg_one_pow_eq_or (R := ℝ) j with hj | hj <;> rw [hj] <;> linarith
  have hstart_sign : 0 < diff start := by
    dsimp [diff]
    rw [hstart, hphase]
    linarith [(lt_div_iff₀ hcosδ).mp hamplt]
  have hsample_sign : diff sample < 0 := by
    dsimp [diff]
    rw [hphase']
    have hcos : 0 < Real.cos (offset + delta) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδsample⟩
    linarith [mul_lt_mul_of_pos_right hamp hcos]
  let ends : ℕ → ℝ
    | 0 => grid 0
    | 1 => start
    | 2 => sample
    | j + 3 => grid (j + 1)
  have hends_mono : StrictMono ends := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases j with _ | _ | _ | j
    · simpa [ends, grid] using hleft₀
    · exact horder
    · exact hsample_grid
    · exact hgrid_mono (Nat.lt_succ_self (j + 1))
  have hends_last : ends (2 * degree + 2) = left + 2 * Real.pi := by
    have hindex : 2 * degree + 2 = (2 * degree - 1) + 3 := by omega
    rw [hindex]
    change grid (2 * degree - 1 + 1) = _
    rw [show 2 * degree - 1 + 1 = 2 * degree by omega]
    dsimp [grid]
    push_cast
    field_simp
  have hends_sign (j : ℕ) : (-1 : ℝ) ^ j * diff (ends j) < 0 := by
    rcases j with _ | _ | _ | j
    · exact hgrid_sign 0
    · simpa [ends] using neg_lt_zero.mpr hstart_sign
    · simpa [ends] using hsample_sign
    · change (-1 : ℝ) ^ (j + 3) * diff (grid (j + 1)) < 0
      simpa [show j + 3 = (j + 1) + 2 by omega, pow_add] using hgrid_sign (j + 1)
  refine too_many_zeros (poly := liftedPoly coeff - liftedComparator degree left amplitude)
    (degree := degree) ?_ ?_ hf ends hends_mono
    (by simp [ends, grid]) hends_last hends_sign
  · intro t
    simp only [diff, cosineSum, eval_sub, liftedPoly_eval, liftedComparator_eval,
      Complex.ofReal_sub, ← mul_sub]
  · simpa only [max_self] using
      natDegree_sub_le_of_le (liftedPoly_degree coeff) (liftedComparator_degree degree left amplitude)

private lemma cosineSum_lower {degree : ℕ} (hdegree : 0 < degree)
    (coeff : Fin (degree + 1) → ℝ) {maximum start sample : ℝ}
    (hmax : 0 < maximum) (hbound : ∀ t, |cosineSum coeff t| ≤ maximum)
    (hstart : cosineSum coeff start = maximum)
    (hclose : (degree : ℝ) * |start - sample| < Real.pi / 2) :
    maximum * Real.cos ((degree : ℝ) * |start - sample|) ≤ cosineSum coeff sample := by
  by_cases hord : start ≤ sample
  · rw [abs_of_nonpos (sub_nonpos.mpr hord), neg_sub] at hclose ⊢
    exact cosineSum_lower_of_ordered hdegree coeff hmax hbound hstart hord hclose
  · have hneg (t : ℝ) : cosineSum coeff (-t) = cosineSum coeff t := by simp [cosineSum]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hord))] at hclose ⊢
    have hdiff : -sample - -start = start - sample := by ring
    have h := cosineSum_lower_of_ordered hdegree coeff hmax hbound (by rwa [hneg])
      (neg_le_neg (le_of_not_ge hord)) (by rwa [hdiff])
    simpa only [hdiff, hneg] using h

theorem hilbert_polynomial_cosine_sampling : Cartan.Spec.hilbert_polynomial_cosine_sampling := by
  intro value _ _ _ degree coeff angles mesh sampleBound hnet hmesh hsamples point hpoint
  obtain ⟨anySample, hanySample, _⟩ := hnet.2.2 0 ⟨le_rfl, Real.pi_pos.le⟩
  have hbound₀ : 0 ≤ sampleBound := (norm_nonneg _).trans (hsamples _ hanySample)
  by_cases hdegree : degree = 0
  · subst degree
    simpa [Cartan.AxialSampling.polynomial, Fin.sum_univ_one] using hsamples _ hanySample
  let evaluate := Cartan.AxialSampling.polynomial coeff
  have hcont : Continuous evaluate := by unfold evaluate Cartan.AxialSampling.polynomial; fun_prop
  obtain ⟨center, hcenter, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont.norm.continuousOn
  let maximum := ‖evaluate center‖
  have hupper (site : ℝ) (hsite : site ∈ Set.Icc (-1 : ℝ) 1) : ‖evaluate site‖ ≤ maximum :=
    hmax hsite
  have hangle₀ : 0 ≤ (degree : ℝ) * mesh := mul_nonneg (Nat.cast_nonneg _) hnet.1
  have hcos : 0 < Real.cos ((degree : ℝ) * mesh) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hmesh⟩
  change ‖evaluate point‖ ≤ _
  apply (hupper point hpoint).trans
  by_cases hmaximum : 0 < maximum
  · let start := Real.arccos center
    obtain ⟨sample, hsample, hdist⟩ := hnet.2.2 start ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    let scalarCoeff (index : Fin (degree + 1)) :=
      inner ℝ (evaluate center) (coeff index)
    have hproject (t : ℝ) : cosineSum scalarCoeff t = inner ℝ (evaluate center) (evaluate (Real.cos t)) := by
      simp [cosineSum, scalarCoeff, evaluate, Cartan.AxialSampling.polynomial, inner_sum,
        real_inner_smul_right]
    have hscalar (t : ℝ) : |cosineSum scalarCoeff t| ≤ maximum ^ 2 := by
      rw [hproject]
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hupper _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
          hmaximum.le)
    have hscalar_center : cosineSum scalarCoeff start = maximum ^ 2 := by
      rw [hproject, Real.cos_arccos hcenter.1 hcenter.2, real_inner_self_eq_norm_sq]
    have hscaled := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg degree : 0 ≤ (degree : ℝ))
    have hlower := cosineSum_lower (Nat.pos_of_ne_zero hdegree) scalarCoeff
      (sq_pos_of_pos hmaximum) hscalar hscalar_center (hscaled.trans_lt hmesh)
    have hcompare := Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg (Nat.cast_nonneg degree) (abs_nonneg (start - sample)))
      (show (degree : ℝ) * mesh ≤ Real.pi by linarith [Real.pi_pos]) hscaled
    have hsample_upper : cosineSum scalarCoeff sample ≤ maximum * sampleBound := by
      rw [hproject]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hsamples _ hsample) hmaximum.le))
    have hfinal := (mul_le_mul_of_nonneg_left hcompare (sq_nonneg maximum)).trans
      (hlower.trans hsample_upper)
    apply (le_div_iff₀ hcos).mpr
    apply le_of_mul_le_mul_left _ hmaximum
    convert hfinal using 1
    ring
  · have hzero : maximum = 0 := le_antisymm (le_of_not_gt hmaximum) (norm_nonneg _)
    rw [hzero]
    exact div_nonneg hbound₀ hcos.le

end Cartan.Proof
