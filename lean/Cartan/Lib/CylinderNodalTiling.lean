import Cartan.Lib.CylinderNodalGrid

noncomputable section

open Set Filter MeasureTheory

namespace Cartan.CylinderNodalTiling

open CylinderNodalGrid

def spanAt (origin step : ℝ) (index : ℕ) : Set ℝ := Ioo (point origin step index 0) (point origin step index 1)

def box (upper : ℝ) (cell : Cell .cylinder) : Set (ℝ × ℝ) :=
  spanAt (start upper) (width upper) cell.row.val ×ˢ spanAt 0 height cell.col.val

def lastX (upper : ℝ) := point (start upper) (width upper) 256 0

theorem measurable_box (upper : ℝ) (cell : Cell .cylinder) : MeasurableSet (box upper cell) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem top_eq : point 0 height 56 0 = Real.pi / 6 := by unfold point height; push_cast; ring

private theorem span_inside {origin step pos : ℝ} (hs : 0 < step) {count : ℕ} (index : Fin count)
    (hp : pos ∈ spanAt origin step index.val) : pos ∈ Ioo origin (point origin step count 0) := by
  have hn : (index.val : ℝ) + 1 ≤ count := by exact_mod_cast index.isLt
  have h0 : (0 : ℝ) ≤ index.val := by positivity
  rcases hp with ⟨ha, hb⟩
  simp only [point, add_zero] at ha hb ⊢
  constructor <;> nlinarith [mul_nonneg hs.le h0, mul_le_mul_of_nonneg_left hn hs.le]

theorem box_in_strip {upper : ℝ} {cell : Cell .cylinder} {pos : ℝ × ℝ}
    (hp : pos ∈ box upper cell) : pos.2 ∈ Ioo 0 (Real.pi / 6) := by
  rw [← top_eq]; exact span_inside height_pos cell.col hp.2

private theorem span_unique {origin step pos : ℝ} (hs : 0 < step) {first second : ℕ}
    (hf : pos ∈ spanAt origin step first) (hg : pos ∈ spanAt origin step second) : first = second := by
  have order {small big : ℕ} (h : small < big) : point origin step small 1 ≤ point origin step big 0 := by
    have hh : (small : ℝ) + 1 ≤ big := by exact_mod_cast h
    simp only [point, add_zero]; gcongr
  rcases lt_trichotomy first second with h | h | h
  · exact False.elim (not_lt_of_ge (order h) (lt_trans hg.1 hf.2))
  · exact h
  · exact False.elim (not_lt_of_ge (order h) (lt_trans hf.1 hg.2))

private theorem box_unique {upper : ℝ} {first second : Cell .cylinder} {pos : ℝ × ℝ}
    (hf : pos ∈ box upper first) (hg : pos ∈ box upper second) : first = second := by
  cases first; cases second
  congr 1
  · exact Fin.ext (span_unique (width_pos _) hf.1 hg.1)
  · exact Fin.ext (span_unique height_pos hf.2 hg.2)

private theorem span_exists {origin step pos : ℝ} (hs : 0 < step) {count : ℕ}
    (hp : pos ∈ Ioo origin (point origin step count 0)) (hedge : ∀ index : ℕ, pos ≠ point origin step index 0) :
    ∃ index : Fin count, pos ∈ spanAt origin step index.val := by
  let coord := (pos - origin) / step
  have h0 : 0 ≤ coord := div_nonneg (sub_nonneg.mpr hp.1.le) hs.le
  have hlast : coord < count := by
    apply (div_lt_iff₀ hs).mpr
    have := hp.2; simp only [point, add_zero] at this; nlinarith
  have hf := Nat.floor_le h0
  have hg := Nat.lt_floor_add_one coord
  refine ⟨⟨⌊coord⌋₊, (Nat.floor_lt h0).mpr hlast⟩, ?_⟩
  have hle := (le_div_iff₀ hs).mp hf
  have hlt := (div_lt_iff₀ hs).mp hg
  constructor
  · apply lt_of_le_of_ne _ (Ne.symm (hedge _))
    unfold point; dsimp; nlinarith
  · unfold point; dsimp; nlinarith

private theorem ae_off_edges (origin step : ℝ) : ∀ᵐ pos : ℝ, ∀ index : ℕ, pos ≠ point origin step index 0 := by
  apply ae_all_iff.mpr
  intro index
  exact compl_mem_ae_iff.mpr (measure_singleton (point origin step index 0))

theorem integral_cells (upper : ℝ) (density : Field ℝ) (pieces : Cell .cylinder → ℝ × ℝ → ℝ)
    (hintegrable : ∀ cell, IntegrableOn (pieces cell) (box upper cell))
    (hlocal : ∀ cell pos, pos ∈ box upper cell → density pos.1 pos.2 = pieces cell pos)
    (htail : ∀ radial angle, radial < start upper ∨ lastX upper < radial → density radial angle = 0) :
    (∫ radial : ℝ, ∫ angle in (0 : ℝ)..(Real.pi / 6), density radial angle) =
      ∑ cell, ∫ pos in box upper cell, pieces cell pos := by
  classical
  let extended cell := (box upper cell).indicator (pieces cell)
  let total (pos : ℝ × ℝ) := ∑ cell, extended cell pos
  have hext cell : Integrable (extended cell) := (hintegrable cell).integrable_indicator (measurable_box ..)
  have htotal : Integrable total := integrable_finsetSum _ fun cell _ => hext cell
  calc
    _ = ∫ radial : ℝ, ∫ angle : ℝ, total (radial, angle) := by
      apply integral_congr_ae
      filter_upwards [ae_off_edges (start upper) (width upper)] with radial hr
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 6), integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [ae_off_edges 0 height] with angle ha
      by_cases hz : angle ∈ Ioo 0 (Real.pi / 6)
      · rw [indicator_of_mem hz]
        by_cases hx : radial ∈ Ioo (start upper) (lastX upper)
        · obtain ⟨row, hrow⟩ := span_exists (width_pos upper) hx hr
          rw [← top_eq] at hz
          obtain ⟨col, hcol⟩ := span_exists height_pos hz ha
          let cell : Cell .cylinder := ⟨row, col⟩
          have hm : (radial, angle) ∈ box upper cell := ⟨hrow, hcol⟩
          rw [hlocal cell _ hm]
          unfold total
          rw [Finset.sum_eq_single cell]
          · exact (indicator_of_mem hm _).symm
          · intro other _ hne
            exact indicator_of_notMem (fun hh => hne (box_unique hh hm)) _
          · simp
        · have hedge0 := hr 0
          simp only [point, Nat.cast_zero, add_zero, mul_zero] at hedge0
          have houter : radial < start upper ∨ lastX upper < radial := by
            have hedgelast := hr 256
            change radial ≠ lastX upper at hedgelast
            simp only [mem_Ioo, not_and_or, not_lt] at hx
            rcases hx with h | h
            · exact Or.inl (lt_of_le_of_ne h hedge0)
            · exact Or.inr (lt_of_le_of_ne h hedgelast.symm)
          rw [htail _ _ houter]
          symm; apply Finset.sum_eq_zero
          intro cell _
          exact indicator_of_notMem (fun hm => hx (span_inside (width_pos _) cell.row hm.1)) _
      · rw [indicator_of_notMem hz]
        symm; apply Finset.sum_eq_zero
        intro cell _
        exact indicator_of_notMem (fun hm => hz (box_in_strip hm)) _
    _ = ∫ pos, total pos := (integral_prod total htotal).symm
    _ = _ := by
      rw [show (∫ pos, total pos) = ∑ cell, ∫ pos, extended cell pos from
        integral_finsetSum _ fun cell _ => hext cell]
      exact Finset.sum_congr rfl fun cell _ => integral_indicator (measurable_box ..)

end Cartan.CylinderNodalTiling
