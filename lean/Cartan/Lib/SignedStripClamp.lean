import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal

namespace Cartan.StripTrial

abbrev Plane := ℝ × ℝ

def clip (cap angular : ℝ) : ℝ := min cap (max 0 (min angular (3 - angular)))

theorem clip_mem {cap : ℝ} (hc : cap ∈ Icc (0 : ℝ) 1) (angular : ℝ) :
    clip cap angular ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min hc.1 (le_max_left ..), (min_le_left ..).trans hc.2⟩

theorem clip_id {cap angular : ℝ} (ha : 0 ≤ angular) (hac : angular ≤ cap) (hc : cap ≤ 1) :
    clip cap angular = angular := by
  simp [clip, min_eq_left (show angular ≤ 3 - angular by linarith), ha, hac]

theorem clip_at_cap {cap angular : ℝ} (h₁ : cap ≤ angular) (h₂ : cap ≤ 3 - angular) :
    clip cap angular = cap := min_eq_left ((le_min h₁ h₂).trans (le_max_right ..))

theorem clip_zero {cap angular : ℝ} (hc : 0 ≤ cap) (ha : angular ≤ 0 ∨ 3 ≤ angular) :
    clip cap angular = 0 := by
  have hh : min angular (3 - angular) ≤ 0 := ha.elim ((min_le_left ..).trans ·)
    (fun h => (min_le_right ..).trans (by linarith))
  simp [clip, hh, hc]

theorem clip_lipschitz (cap : ℝ) : LipschitzWith 1 (clip cap) := by
  have flip : LipschitzWith 1 (fun z : ℝ => 3 - z) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show 3 - x - (3 - y) = -(x - y) by ring, abs_neg]
  unfold clip
  simpa only [max_self, id_eq] using ((LipschitzWith.id.min flip).const_max 0).const_min cap

def extend (height : Plane → ℝ) (cap : ℝ) (point : Plane) : ℝ :=
  height (point.1, clip cap point.2)

theorem extend_lipschitz {height : Plane → ℝ} {lip : ℝ≥0}
    (hlip : LipschitzOnWith lip height (univ ×ˢ Icc (0 : ℝ) 1))
    {cap : ℝ} (hc : cap ∈ Icc (0 : ℝ) 1) : LipschitzWith lip (extend height cap) := by
  have hs : LipschitzWith 1 (fun point : Plane => clip cap point.2) := by
    simpa only [Function.comp_def, mul_one] using
      (clip_lipschitz cap).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ))
  have hp : LipschitzWith 1 (fun point : Plane => (point.1, clip cap point.2)) := by
    simpa using (LipschitzWith.prod_fst.prodMk hs)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hlip.dist_le_mul _ ⟨mem_univ _, clip_mem hc _⟩ _ ⟨mem_univ _, clip_mem hc _⟩).trans
    (mul_le_mul_of_nonneg_left (by simpa using hp.dist_le_mul x y) lip.coe_nonneg)

def average (kernel : ContDiffBump (0 : Plane)) (height : Plane → ℝ) : Plane → ℝ :=
  kernel.normed volume ⋆[lsmul ℝ ℝ, volume] height

theorem average_congr (kernel : ContDiffBump (0 : Plane)) {left right : Plane → ℝ} {p q : Plane}
    (agree : ∀ shift : Plane, ‖shift‖ < kernel.rOut → left (p - shift) = right (q - shift)) :
    average kernel left p = average kernel right q := by
  apply integral_congr_ae
  filter_upwards [] with shift
  by_cases hz : kernel.normed volume shift = 0
  · simp [hz]
  · have hm : shift ∈ Function.support (kernel.normed volume) := hz
    rw [kernel.support_normed_eq] at hm
    rw [agree shift (by simpa using hm)]

theorem average_zero (kernel : ContDiffBump (0 : Plane)) {height : Plane → ℝ} {p : Plane}
    (zero : ∀ shift : Plane, ‖shift‖ < kernel.rOut → height (p - shift) = 0) :
    average kernel height p = 0 := by
  calc
    _ = average kernel (fun _ => 0) p := average_congr kernel (q := p) zero
    _ = 0 := by simp [average, convolution_def]

def reflect (point : Plane) : Plane := (point.1, -point.2)

def unsigned (kernel : ContDiffBump (0 : Plane)) (height : Plane → ℝ) : Plane → ℝ :=
  average kernel (extend height (1 - 2 * kernel.rOut))

def signed (kernel : ContDiffBump (0 : Plane)) (height : Plane → ℝ) (point : Plane) : ℝ :=
  unsigned kernel height point - unsigned kernel height (reflect point)

theorem signed_odd (kernel : ContDiffBump (0 : Plane)) (height : Plane → ℝ) (x z : ℝ) :
    signed kernel height (x, -z) = -signed kernel height (x, z) := by
  simp [signed, reflect]

theorem cap_mem {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8) :
    1 - 2 * kernel.rOut ∈ Icc (0 : ℝ) 1 := by
  have := kernel.rOut_pos
  constructor <;> linarith

private theorem shift_angular {shift : Plane} {r : ℝ} (ht : ‖shift‖ < r) :
    -r < shift.2 ∧ shift.2 < r := by
  exact abs_lt.mp ((norm_snd_le shift).trans_lt ht)

theorem unsigned_zero {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8)
    {height : Plane → ℝ} (seam : ∀ x, height (x, 0) = 0) (x z : ℝ)
    (hz : z ≤ -kernel.rOut ∨ 3 + kernel.rOut ≤ z) : unsigned kernel height (x, z) = 0 := by
  apply average_zero
  intro shift ht
  obtain ⟨hlo, hhi⟩ := shift_angular ht
  change height (x - shift.1, clip _ (z - shift.2)) = 0
  rw [clip_zero (cap_mem hr).1 (by rcases hz with hz | hz <;> [left; right] <;> linarith), seam]

theorem signed_radial {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8)
    {height : Plane → ℝ} {radius : ℝ}
    (tail : ∀ x z, radius ≤ |x| → z ∈ Icc (0 : ℝ) 1 → height (x, z) = 0)
    (x z : ℝ) (hx : radius + 1 ≤ |x|) : signed kernel height (x, z) = 0 := by
  have hu (w : ℝ) : unsigned kernel height (x, w) = 0 := by
    apply average_zero
    intro shift ht
    apply tail _ _ _ (clip_mem (cap_mem hr) _)
    have hh : |shift.1| < kernel.rOut := (norm_fst_le shift).trans_lt ht
    have := abs_sub_abs_le_abs_sub x shift.1
    change radius ≤ |x - shift.1|
    linarith
  simp [signed, reflect, hu]

theorem signed_compact {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8)
    {height : Plane → ℝ} (seam : ∀ x, height (x, 0) = 0) {radius : ℝ}
    (tail : ∀ x z, radius ≤ |x| → z ∈ Icc (0 : ℝ) 1 → height (x, z) = 0) :
    HasCompactSupport (signed kernel height) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-(radius + 1)) (radius + 1) ×ˢ Icc (-4 : ℝ) 4))
  rintro ⟨x, z⟩ hp
  by_cases hx : radius + 1 ≤ |x|
  · exact signed_radial hr tail x z hx
  have hx' := abs_lt.mp (lt_of_not_ge hx)
  have hz : z < -4 ∨ 4 < z := by
    by_contra! hz
    exact hp ⟨⟨hx'.1.le, hx'.2.le⟩, hz⟩
  have zero (w : ℝ) (h : w < -4 ∨ 4 < w) : unsigned kernel height (x, w) = 0 := by
    apply unsigned_zero hr seam
    rcases h with h | h <;> [left; right] <;> linarith
  simp [signed, reflect, zero z hz, zero (-z) (by rcases hz with h | h <;> [right; left] <;> linarith)]

theorem signed_collar {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8)
    {height : Plane → ℝ} (seam : ∀ x, height (x, 0) = 0) (x z : ℝ)
    (hz : |z - 1| ≤ kernel.rOut) : signed kernel height (x, z) = signed kernel height (x, 1) := by
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz
  have positive := kernel.rOut_pos
  have hu : unsigned kernel height (x, z) = unsigned kernel height (x, 1) := by
    apply average_congr
    intro shift ht
    obtain ⟨hlo, hhi⟩ := shift_angular ht
    change height (x - shift.1, clip _ (z - shift.2)) = height (x - shift.1, clip _ (1 - shift.2))
    rw [clip_at_cap (angular := z - shift.2) (by linarith) (by linarith),
      clip_at_cap (angular := 1 - shift.2) (by linarith) (by linarith)]
  simp [signed, reflect, hu, unsigned_zero hr seam x (-z) (Or.inl (by linarith)),
    unsigned_zero hr seam x (-1) (Or.inl (by linarith))]

theorem signed_interior {kernel : ContDiffBump (0 : Plane)} (hr : kernel.rOut ≤ 1 / 8)
    {height : Plane → ℝ} (seam : ∀ x, height (x, 0) = 0) (x z : ℝ)
    (hzlo : kernel.rOut ≤ z) (hzhi : z + 3 * kernel.rOut ≤ 1) :
    signed kernel height (x, z) = average kernel (extend height 1) (x, z) := by
  change unsigned kernel height (x,z) - unsigned kernel height (x,-z) = _
  rw [unsigned_zero hr seam x (-z) (Or.inl (by linarith)), sub_zero]
  apply average_congr
  intro shift ht
  obtain ⟨hlo, hhi⟩ := shift_angular ht
  have pos := kernel.rOut_pos
  change height (x - shift.1, clip _ (z - shift.2)) = height (x - shift.1, clip _ (z - shift.2))
  rw [clip_id (cap := 1 - 2 * kernel.rOut) (by linarith) (by linarith) (by linarith),
    clip_id (cap := 1) (by linarith) (by linarith) le_rfl]

end Cartan.StripTrial
