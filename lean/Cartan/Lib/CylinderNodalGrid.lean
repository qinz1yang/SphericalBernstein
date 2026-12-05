import Cartan.Defs

noncomputable section

open Set Filter Topology

namespace Cartan.CylinderNodalGrid

def start (upper : ℝ) := Real.log (leftCut upper)
def width (upper : ℝ) := (Real.log 16 - start upper) / 256
def height : ℝ := Real.pi / (6 * 56)

theorem width_pos (upper : ℝ) : 0 < width upper := by
  unfold width start leftCut
  split <;> apply div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))) (by norm_num)

theorem height_pos : 0 < height := by unfold height; positivity

def point (origin step : ℝ) (index : ℕ) (coord : ℝ) := origin + step * (index + coord)

def localCoord (origin step : ℝ) (index : ℕ) (pos : ℝ) := (pos - origin) / step - index

theorem local_point (origin : ℝ) {step : ℝ} (hs : step ≠ 0) (index : ℕ) (coord : ℝ) :
    localCoord origin step index (point origin step index coord) = coord := by
  unfold localCoord point
  field_simp; ring

theorem point_local (origin : ℝ) {step : ℝ} (hs : step ≠ 0) (index : ℕ) (pos : ℝ) :
    point origin step index (localCoord origin step index pos) = pos := by
  unfold localCoord point
  field_simp; ring

theorem local_mem (origin : ℝ) {step : ℝ} (hs : 0 < step) (index : ℕ) {pos : ℝ} :
    pos ∈ Ioo (point origin step index 0) (point origin step index 1) ↔
    localCoord origin step index pos ∈ Ioo 0 1 := by
  simp only [point, localCoord, add_zero, mem_Ioo]
  constructor
  · rintro ⟨hleft, hright⟩
    constructor
    · apply sub_pos.mpr; apply (lt_div_iff₀ hs).mpr; linarith [mul_comm (index : ℝ) step]
    · apply sub_lt_iff_lt_add.mpr; apply (div_lt_iff₀ hs).mpr; nlinarith
  · rintro ⟨hleft, hright⟩
    have hl := (lt_div_iff₀ hs).mp (sub_pos.mp hleft)
    have hr := (div_lt_iff₀ hs).mp (sub_lt_iff_lt_add.mp hright)
    constructor <;> nlinarith

def tent (origin step : ℝ) (node : ℕ) (pos : ℝ) : ℝ :=
  max (1 - |(pos - origin) / step - node|) 0

def shape (node index : ℕ) (coord : ℝ) : ℝ :=
  if node = index then 1 - coord else if node = index + 1 then coord else 0

def slope (node index : ℕ) : ℝ :=
  if node = index then -1 else if node = index + 1 then 1 else 0

theorem shape_deriv (node index : ℕ) (coord : ℝ) :
    HasDerivAt (shape node index) (slope node index) coord := by
  unfold shape slope
  split_ifs <;> first | simpa using (hasDerivAt_id' coord).const_sub 1 |
    exact hasDerivAt_id' coord | exact hasDerivAt_const coord 0

theorem tent_point (origin : ℝ) {step : ℝ} (hs : step ≠ 0) (node index : ℕ)
    {coord : ℝ} (hc : coord ∈ Icc 0 1) :
    tent origin step node (point origin step index coord) = shape node index coord := by
  have he : (point origin step index coord - origin) / step = index + coord := by
    unfold point; field_simp; ring
  obtain ⟨hc0, hc1⟩ := hc
  simp only [tent, he, shape]
  split_ifs with hn hn
  · subst node
    rw [show (index : ℝ) + coord - index = coord by ring, abs_of_nonneg hc0, max_eq_left (by linarith)]
  · subst node
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · by_cases hlo : node < index
    · have hh : (node : ℝ) + 1 ≤ index := by exact_mod_cast hlo
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    · have hh : index + 2 ≤ node := by omega
      have hh' : (index : ℝ) + 2 ≤ node := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]

theorem shape_nodeHat (cell : Cell .cylinder) (node : Fin 14280) (time angle : ℝ) :
    trialHat cell node time angle = shape (node.val / 56 + 1) cell.row.val time *
      shape (node.val % 56 + 1) cell.col.val angle := rfl

theorem tent_zero_left (origin : ℝ) {step : ℝ} (hs : 0 < step) {node : ℕ} (hn : 1 ≤ node)
    {pos : ℝ} (hp : pos ≤ origin) : tent origin step node pos = 0 := by
  have hd : (pos - origin) / step ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hn' : (1 : ℝ) ≤ node := by exact_mod_cast hn
  unfold tent
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]

theorem tent_zero_right (origin : ℝ) {step : ℝ} (hs : 0 < step) (node : ℕ) {pos : ℝ}
    (hp : point origin step node 1 ≤ pos) : tent origin step node pos = 0 := by
  have hd : (node : ℝ) + 1 ≤ (pos - origin) / step := by
    apply (le_div_iff₀ hs).mpr
    unfold point at hp; nlinarith
  unfold tent
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]

end Cartan.CylinderNodalGrid
