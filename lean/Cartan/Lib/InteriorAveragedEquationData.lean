import Cartan.Lib.InteriorJetAveraging

noncomputable section

open Metric Cartan.DivergenceJets Set

namespace Cartan.InteriorJetAveraging

theorem eighth_of_approximation {scale gap size cap : ℝ} (scalePos : 0 < scale) (gapNonneg : 0 ≤ gap) (capNonneg : 0 ≤ cap)
    (far : size ≤ 2 * cap) (fast : size ≤ cap / scale * gap)
    (slow : size ≤ 2 * cap * scale + cap * gap) : size ≤ 3 * cap * gap ^ (1 / 8 : ℝ) := by
  by_cases small : gap ≤ 1
  · have sqrtLe : Real.sqrt gap ≤ gap ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp gapNonneg small (by norm_num) (by norm_num)
    have sq := Real.sq_sqrt gapNonneg
    have root := Real.sqrt_nonneg gap
    have rootLe : Real.sqrt gap ≤ 1 := (Real.sqrt_le_one.mpr small)
    have gapLe : gap ≤ Real.sqrt gap := by nlinarith [mul_nonneg root (sub_nonneg.mpr rootLe)]
    suffices size ≤ 3 * cap * Real.sqrt gap from this.trans (mul_le_mul_of_nonneg_left sqrtLe (by positivity))
    by_cases close : Real.sqrt gap ≤ scale
    · have gapBound : gap ≤ scale * Real.sqrt gap := by nlinarith [mul_le_mul_of_nonneg_right close root]
      have prod := mul_le_mul_of_nonneg_left gapBound capNonneg
      have : cap / scale * gap ≤ cap * Real.sqrt gap := by
        rw [div_mul_eq_mul_div, div_le_iff₀ scalePos]; linarith
      nlinarith [fast.trans this, mul_nonneg capNonneg root]
    · have part := mul_le_mul_of_nonneg_left (le_of_not_ge close) capNonneg
      linarith [mul_le_mul_of_nonneg_left gapLe capNonneg]
  · have powLe := Real.one_le_rpow (le_of_not_ge small) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    linarith [mul_le_mul_of_nonneg_left powLe (show 0 ≤ 3 * cap by positivity)]

variable {dim : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target] [CompleteSpace Target]

theorem averaged_source_holder {field : Space dim → Target} {op : Space dim → Target →L[ℝ] ℝ}
    {source : Space dim → ℝ} {size data : ℝ} (fieldCont : Continuous field)
    (fieldBound : ∀ pos, ‖field pos‖ ≤ size) (dataNonneg : 0 ≤ data)
    (opBound : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ‖op pos‖ ≤ data)
    (opLip : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ∀ loc ∈ ball (0 : Space dim) (7 / 4),
      ‖op pos - op loc‖ ≤ data * ‖pos - loc‖)
    (sourceLip : ∀ pos ∈ ball (0 : Space dim) (7 / 4), ∀ loc ∈ ball (0 : Space dim) (7 / 4),
      ‖source pos - source loc‖ ≤ data * ‖pos - loc‖)
    (equation : ∀ pos ∈ ball (0 : Space dim) (7 / 4), op pos (field pos) = source pos) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ scale : ℝ, 0 < scale → scale ≤ 1 / 4 →
      ∀ point ∈ ball (0 : Space dim) (3 / 2), ∀ other ∈ ball (0 : Space dim) (3 / 2),
        ‖op point (average scale field point) - op other (average scale field other)‖ ≤
          bound * ‖point - other‖ ^ (1 / 8 : ℝ) := by
  have sizeNonneg := (norm_nonneg _).trans (fieldBound 0)
  have massNonneg := derivativeMass_nonneg (dim := dim)
  let cap := data * size + data + data * (derivativeMass dim * size)
  have capNonneg : 0 ≤ cap := by dsimp [cap]; positivity
  have errLe : data * size + data ≤ cap := le_add_of_nonneg_right (mul_nonneg dataNonneg (mul_nonneg massNonneg sizeNonneg))
  have supLe : data * size ≤ cap := by linarith
  have dataLe : data ≤ cap := by linarith [mul_nonneg dataNonneg sizeNonneg]
  refine ⟨3 * cap, by positivity, fun scale posScale small point pointMem other otherMem => ?_⟩
  have scaleLe : scale ≤ 1 := by linarith
  have inc : ball (0 : Space dim) (3 / 2) ⊆ ball 0 (7 / 4) := ball_subset_ball (by norm_num)
  have avgBound (arg : Space dim) : ‖average scale field arg‖ ≤ size := norm_average_le fun _ _ => fieldBound _
  let sampled := fun arg => op arg (average scale field arg)
  have supBound (arg) (mem : arg ∈ ball (0 : Space dim) (3 / 2)) : ‖sampled arg‖ ≤ cap :=
    ((op arg).le_opNorm _).trans ((mul_le_mul (opBound _ (inc mem)) (avgBound _) (norm_nonneg _) dataNonneg).trans supLe)
  have approx (arg) (mem : arg ∈ ball (0 : Space dim) (3 / 2)) : ‖sampled arg - source arg‖ ≤ cap * scale := by
    dsimp only [sampled]
    rw [map_average _ fieldCont, average_sub_const (value := fun pos => op arg (field pos)) ((op arg).continuous.comp fieldCont)]
    apply norm_average_le
    intro shift shiftSmall
    let loc := arg - scale • shift
    have distLe : ‖arg - loc‖ ≤ scale := by
      simp only [loc, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos posScale]
      exact mul_le_of_le_one_right posScale.le shiftSmall.le
    have locMem : loc ∈ ball (0 : Space dim) (7 / 4) := by
      rw [mem_ball_zero_iff] at mem ⊢
      have tri := norm_sub_le arg (arg - loc)
      rw [sub_sub_cancel] at tri
      linarith
    calc
      _ = ‖(op arg - op loc) (field loc) + (source loc - source arg)‖ := by
        rw [← equation loc locMem]; simp [loc, sub_apply]
      _ ≤ ‖(op arg - op loc) (field loc)‖ + ‖source loc - source arg‖ := norm_add_le ..
      _ ≤ (data * scale) * size + data * scale := by
        apply add_le_add
        · exact ((op arg - op loc).le_opNorm _).trans (mul_le_mul
            ((opLip _ (inc mem) _ locMem).trans (mul_le_mul_of_nonneg_left distLe dataNonneg))
            (fieldBound _) (norm_nonneg _) (by positivity))
        · rw [norm_sub_rev]; exact (sourceLip _ (inc mem) _ locMem).trans (mul_le_mul_of_nonneg_left distLe dataNonneg)
      _ ≤ cap * scale := by nlinarith [mul_le_mul_of_nonneg_right errLe posScale.le]
  let gap := ‖point - other‖
  have gapNonneg : 0 ≤ gap := norm_nonneg _
  apply eighth_of_approximation posScale gapNonneg capNonneg
  · exact (norm_sub_le ..).trans (by linarith [supBound point pointMem, supBound other otherMem])
  · have changeOp := (op point - op other).le_opNorm (average scale field other)
    have changeValue := (op point).le_opNorm (average scale field point - average scale field other)
    calc
      _ ≤ ‖op point (average scale field point - average scale field other)‖ +
          ‖(op point - op other) (average scale field other)‖ := by
        rw [map_sub, sub_apply]; exact norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ data * ((derivativeMass dim * size / scale) * gap) + (data * gap) * size :=
        add_le_add (changeValue.trans (mul_le_mul (opBound _ (inc pointMem))
          (average_variation fieldCont fieldBound posScale _ _) (norm_nonneg _) dataNonneg))
          (changeOp.trans (mul_le_mul (opLip _ (inc pointMem) _ (inc otherMem)) (avgBound _) (norm_nonneg _) (by positivity)))
      _ ≤ cap / scale * gap := by
        have h : data * size * scale ≤ data * size := mul_le_of_le_one_right (by positivity) scaleLe
        have : data * (derivativeMass dim * size) + data * size * scale ≤ cap := by dsimp [cap]; linarith
        convert mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right posScale).2 this) gapNonneg using 1 <;> field_simp <;> ring
  · have mid := sourceLip _ (inc pointMem) _ (inc otherMem)
    have last := approx other otherMem
    rw [norm_sub_rev] at last
    have first := norm_sub_le_norm_sub_add_norm_sub (sampled point) (source point) (sampled other)
    have second := norm_sub_le_norm_sub_add_norm_sub (source point) (source other) (sampled other)
    change ‖sampled point - sampled other‖ ≤ _
    linarith [approx point pointMem, (mid.trans (mul_le_mul_of_nonneg_right dataLe gapNonneg))]

end Cartan.InteriorJetAveraging
