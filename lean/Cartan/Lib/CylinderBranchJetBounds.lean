import Cartan.Defs

noncomputable section

open Set Matrix

namespace Cartan.CylinderBranchJetBounds

theorem spectral_parameter {low high param : ℝ} (window : spectralCase low high)
    (member : param ∈ Icc low high) : 0 ≤ param ∧ geoParams param := by
  rcases member with ⟨lower, upper⟩
  rcases window with ⟨index, rfl, rfl⟩ | ⟨dim, evenDim, small, _, rfl, rfl⟩
  · have cap : (index.val : ℝ) < 128 := by exact_mod_cast index.isLt
    have nonneg := le_trans (by positivity : 0 ≤ (index.val : ℝ) / 16384) lower
    exact ⟨nonneg, Or.inl ⟨nonneg, by linarith⟩⟩
  · have fixed := le_antisymm upper lower
    subst param
    have size : (8 : ℝ) ≤ dim := by exact_mod_cast small
    have denom : 0 < (dim : ℝ) - 1 := by linarith
    refine ⟨by positivity, ?_⟩
    by_cases eight : dim = 8
    · subst dim; right; norm_num
    · left
      obtain ⟨half, parity⟩ := evenDim
      have big : 10 ≤ dim := by omega
      have castBig : (10 : ℝ) ≤ dim := by exact_mod_cast big
      exact ⟨by positivity, (div_le_iff₀ denom).2 (by linarith)⟩

def jetDensity (sl : Slice) (speedZ shift : ℝ) (vel : Coords 2) (value : ℝ) : ℝ :=
  let sq := 1 + sl.speed ^ 2
  let time := vel 0 - sl.drift * vel 1
  let mean := ∑ index, sl.curv index
  sl.jac * √sq * (time ^ 2 / sq ^ 2 + vel 1 ^ 2 / (sq * sl.length ^ 2) -
    2 * mean * sl.speed * value * time / sq + 2 * sl.speed * speedZ * value * vel 1 /
    (sq * sl.length ^ 2) + (mean ^ 2 - (∑ index, sl.curv index ^ 2) - 4) * value ^ 2 +
    shift * (value ^ 2 + time ^ 2 / sq + vel 1 ^ 2 / sl.length ^ 2))

theorem jetDensity_polar (sl : Slice) (speedZ shift : ℝ) (vel : Coords 2) (value : ℝ) :
    (formOf (jetDensity sl speedZ shift)).eval vel value = jetDensity sl speedZ shift vel value := by
  simp [formOf, Form.eval, quadratic, dotProduct, mulVec, Fin.sum_univ_two, jetDensity,
    Pi.single_apply, div_eq_mul_inv]; ring

theorem shiftedForm_eval (data : MovingData) (param shift logq label : ℝ) (vel : Coords 2)
    (value : ℝ) : (shiftedForm data param shift logq label).eval vel value =
      jetDensity (measureSlice (angularSlice data param) param logq label)
        (deriv (fun zz => (measureSlice (angularSlice data param) param logq zz).speed) label)
        shift vel value := jetDensity_polar ..

private theorem unamplify {gamma coeff bound : ℝ} (large : 1 ≤ gamma)
    (bounded : |gamma * coeff| ≤ bound) : |coeff| ≤ bound := by
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ gamma)] at bounded
  exact (le_mul_of_one_le_left (abs_nonneg _) large).trans bounded

private theorem term_bound {coeff first second energy : ℝ} (hc : |coeff| ≤ 4096)
    (hf : first ^ 2 ≤ energy) (hs : second ^ 2 ≤ energy) :
    |coeff * first * second| ≤ 4096 * energy := by
  rw [abs_mul, abs_mul, mul_assoc]
  apply mul_le_mul hc _ (by positivity) (by norm_num)
  nlinarith [sq_nonneg (|first| - |second|), sq_abs first, sq_abs second]

theorem minus_bound {data : MovingData} {param logq label : ℝ} (nonneg : 0 ≤ param)
    (branch : branchNorm data param) (member : label ∈ Ioo 0 (Real.pi / 6))
    (vel : Coords 2) (value : ℝ) :
    |(shiftedForm data param (-1/256) logq label).eval vel value| ≤
      36864 * (vel 0 ^ 2 + vel 1 ^ 2 + value ^ 2) := by
  let base := shiftedForm data param (-1/256) logq label
  let gamma := timeRate param logq
  let amp := amplified base gamma
  obtain ⟨_, _, _, _, rows, last⟩ := branch logq label member
  change ∀ idx, (∑ col, |amp.principal idx col|) + |amp.linear idx| < 4096 at rows
  change |amp.potential| + (∑ col, |amp.linear col|) < 4096 at last
  have large : 1 ≤ gamma := by
    change 1 ≤ √(1 + param / Real.exp (2 * logq))
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith [div_nonneg nonneg (Real.exp_pos (2 * logq)).le]
  have entry (row col : Fin 2) : |amp.principal row col| ≤ 4096 := by
    have pair := rows row
    rw [Fin.sum_univ_two] at pair
    fin_cases col <;> dsimp <;> linarith [abs_nonneg (amp.linear row),
      abs_nonneg (amp.principal row 0), abs_nonneg (amp.principal row 1)]
  have linear (row : Fin 2) : |amp.linear row| ≤ 4096 := by
    have pair := rows row
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun col _ => abs_nonneg (amp.principal row col))]
  have potential : |base.potential| ≤ 4096 := by
    change |amp.potential| ≤ 4096
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun col _ => abs_nonneg (amp.linear col))]
  have coeff (row col : Fin 2) : |base.principal row col| ≤ 4096 := by
    have bound := entry row col
    by_cases same : row = col
    · simpa [amp, amplified, same] using bound
    · exact unamplify large (by simpa [amp, amplified, same] using bound)
  have lin0 := unamplify large (linear 0 : |gamma * base.linear 0| ≤ 4096)
  have lin1 : |base.linear 1| ≤ 4096 := linear 1
  let energy := vel 0 ^ 2 + vel 1 ^ 2 + value ^ 2
  have first : vel 0 ^ 2 ≤ energy := by dsimp [energy]; nlinarith [sq_nonneg (vel 1), sq_nonneg value]
  have second : vel 1 ^ 2 ≤ energy := by dsimp [energy]; nlinarith [sq_nonneg (vel 0), sq_nonneg value]
  have height : value ^ 2 ≤ energy := by dsimp [energy]; nlinarith [sq_nonneg (vel 0), sq_nonneg (vel 1)]
  change |base.eval vel value| ≤ 36864 * energy
  have polynomial : base.eval vel value =
      base.principal 0 0 * vel 0 * vel 0 + base.principal 0 1 * vel 0 * vel 1 +
      base.principal 1 0 * vel 1 * vel 0 + base.principal 1 1 * vel 1 * vel 1 +
      2 * (base.linear 0 * vel 0 * value) + 2 * (base.linear 1 * vel 1 * value) -
      base.potential * value * value := by
    simp [Form.eval, quadratic, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [polynomial]
  grw [abs_sub, abs_add_le, abs_add_le, abs_add_le, abs_add_le, abs_add_le]
  rw [abs_mul (2 : ℝ), abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  linarith [term_bound (coeff 0 0) first first, term_bound (coeff 0 1) first second,
    term_bound (coeff 1 0) second first, term_bound (coeff 1 1) second second,
    term_bound lin0 first height, term_bound lin1 second height, term_bound potential height height,
    show 0 ≤ energy by dsimp [energy]; positivity]

theorem plus_bound {data : MovingData} {param logq label : ℝ} (nonneg : 0 ≤ param)
    (branch : branchNorm data param) (member : label ∈ Ioo 0 (Real.pi / 6))
    (vel : Coords 2) (value : ℝ) :
    |(shiftedForm data param (1/256) logq label).eval vel value| ≤
      38400 * (vel 0 ^ 2 + vel 1 ^ 2 + value ^ 2) := by
  let sl := measureSlice (angularSlice data param) param logq label
  let sq := 1 + sl.speed ^ 2
  let time := vel 0 - sl.drift * vel 1
  let energy := vel 0 ^ 2 + vel 1 ^ 2 + value ^ 2
  have sqOne : 1 ≤ sq := by dsimp [sq]; linarith [sq_nonneg sl.speed]
  have sqPos : 0 < sq := by linarith
  obtain ⟨lenBounds, massBounds, _, driftBound, _, _⟩ := branch logq label member
  change sl.length ^ 2 ∈ Icc (1/256 : ℝ) 256 at lenBounds
  change sl.jac * √sq ∈ Icc (1/256 : ℝ) 256 at massBounds
  change sl.drift ^ 2 ≤ 256 at driftBound
  have lenPos : 0 < sl.length ^ 2 := lt_of_lt_of_le (by norm_num) lenBounds.1
  have timeBound : time ^ 2 ≤ 2 * vel 0 ^ 2 + 512 * vel 1 ^ 2 := by
    dsimp [time]
    nlinarith [sq_nonneg (vel 0 + sl.drift * vel 1),
      mul_le_mul_of_nonneg_right driftBound (sq_nonneg (vel 1))]
  have timeDiv := div_le_self (sq_nonneg time) sqOne
  have angleDiv : vel 1 ^ 2 / sl.length ^ 2 ≤ 256 * vel 1 ^ 2 := by
    apply (div_le_iff₀ lenPos).2
    nlinarith [mul_le_mul_of_nonneg_right lenBounds.1 (sq_nonneg (vel 1))]
  let correction := sl.jac * √sq / 128 * (value ^ 2 + time ^ 2 / sq + vel 1 ^ 2 / sl.length ^ 2)
  have corrPos : 0 ≤ correction := by
    have massPos : 0 ≤ sl.jac * √sq := le_trans (by norm_num) massBounds.1
    dsimp only [correction]; positivity
  have corrBound : correction ≤ 1536 * energy := by
    calc correction ≤ 2 * (value ^ 2 + time ^ 2 / sq + vel 1 ^ 2 / sl.length ^ 2) := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           linarith [massBounds.2]
         _ ≤ _ := by dsimp [energy]; linarith [sq_nonneg value, sq_nonneg (vel 0)]
  have difference : (shiftedForm data param (1/256) logq label).eval vel value =
      (shiftedForm data param (-1/256) logq label).eval vel value + correction := by
    rw [shiftedForm_eval, shiftedForm_eval]
    dsimp only [jetDensity, correction, time, sq, sl]; ring
  rw [difference]
  grw [abs_add_le, abs_of_nonneg corrPos, minus_bound nonneg branch member vel value]
  change 36864 * energy + correction ≤ 38400 * energy
  linarith [show 0 ≤ energy by dsimp [energy]; positivity]

end Cartan.CylinderBranchJetBounds
