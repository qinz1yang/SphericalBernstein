import Cartan.Defs

noncomputable section

open Set MeasureTheory

namespace Cartan.CylinderSquareIntegration

theorem cells_sum (field : Cell .cylinder → ℝ) : ∑ cell, field cell =
    ∑ row : Fin 256, ∑ col : Fin 56, field ⟨row, col⟩ := by
  let equiv : Cell .cylinder ≃ Fin 256 × Fin 56 :=
    ⟨fun cell => (cell.row, cell.col), fun pair => ⟨pair.1, pair.2⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.sum_equiv equiv field (fun pair => field ⟨pair.1, pair.2⟩)
    (fun _ => rfl)).trans (Fintype.sum_prod_type _)

theorem sum_faces {count : ℕ} (trace : Fin (count + 1) → ℝ) :
    ∑ index : Fin count, (trace index.succ - trace index.castSucc) = trace (Fin.last count) - trace 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ trace, Fin.sum_univ_castSucc trace]

theorem interval_cell (field : ℝ → ℝ) (start width : ℝ) (index : ℕ) :
    (∫ arg in (0 : ℝ)..1, width * field (start + width * (index + arg))) =
    ∫ arg in (start + width * index)..(start + width * (index + 1)), field arg := by
  simp_rw [mul_add width, ← add_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_add_mul]
  simp

theorem partition_interval {field : ℝ → ℝ} (hf : Continuous field) (start width : ℝ) (count : ℕ) :
    (∑ index : Fin count, ∫ arg in (0 : ℝ)..1, width * field (start + width * (index.val + arg))) =
    ∫ arg in start..(start + width * count), field arg := by
  simp_rw [interval_cell]
  let edge (index : ℕ) := start + width * index
  change (∑ index : Fin count, ∫ arg in edge index.val..(start + width * (index.val + 1)), field arg) = _
  have convertEdge (index : ℕ) : start + width * ((index : ℝ) + 1) = edge (index + 1) := by simp [edge]
  simp_rw [convertEdge]
  rw [Fin.sum_univ_eq_sum_range (fun index => ∫ arg in edge index..edge (index + 1), field arg),
    intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable _ _)]
  simp [edge]

theorem square_congr {first second : Field ℝ}
    (heq : ∀ time angle, angle ∈ Ioo (0:ℝ) 1 → first time angle = second time angle) :
    squareIntegral first = squareIntegral second := by
  apply intervalIntegral.integral_congr; intro time _
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one (heq time)

theorem square_sub {first second : Field ℝ} (hf : Continuous (Function.uncurry first))
    (hs : Continuous (Function.uncurry second)) :
    squareIntegral (fun time angle => first time angle - second time angle) =
      squareIntegral first - squareIntegral second := by
  unfold squareIntegral
  simp_rw [intervalIntegral.integral_sub ((hf.uncurry_left _).intervalIntegrable _ _)
    ((hs.uncurry_left _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_sub <;>
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by assumption) _ _).intervalIntegrable _ _

theorem square_swap {field : Field ℝ} (hf : Continuous (Function.uncurry field)) :
    squareIntegral field = ∫ angle in (0 : ℝ)..1, ∫ time in (0 : ℝ)..1, field time angle := by
  unfold squareIntegral
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hf.continuousOn).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem square_derivatives {first second dFirst dSecond : Field ℝ}
    (hc₁ : Continuous (Function.uncurry dFirst)) (hc₂ : Continuous (Function.uncurry dSecond))
    (hd₁ : ∀ time angle, HasDerivAt (fun arg => first arg angle) (dFirst time angle) time)
    (hd₂ : ∀ time angle, HasDerivAt (second time) (dSecond time angle) angle) :
    squareIntegral (fun time angle => dFirst time angle + dSecond time angle) =
      (∫ angle in (0 : ℝ)..1, first 1 angle - first 0 angle) +
      ∫ time in (0 : ℝ)..1, second time 1 - second time 0 := by
  have splitAdd : squareIntegral (fun time angle => dFirst time angle + dSecond time angle) =
      squareIntegral dFirst + squareIntegral dSecond := by
    unfold squareIntegral
    simp_rw [intervalIntegral.integral_add ((hc₁.uncurry_left _).intervalIntegrable _ _)
      ((hc₂.uncurry_left _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_add <;>
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by assumption) _ _).intervalIntegrable _ _
  rw [splitAdd, square_swap hc₁]; congr 1
  · apply intervalIntegral.integral_congr; intro angle _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun time _ => hd₁ time angle)
      ((hc₁.uncurry_right angle).intervalIntegrable _ _)
  · apply intervalIntegral.integral_congr; intro time _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun angle _ => hd₂ time angle)
      ((hc₂.uncurry_left time).intervalIntegrable _ _)

theorem partition_rectangle {field : ℝ × ℝ → ℝ} (hf : Continuous field) (start dx dz : ℝ)
    (rows cols : ℕ) :
    (∑ row : Fin rows, ∑ col : Fin cols, squareIntegral (fun time angle =>
      dx * (dz * field (start + dx * (row.val + time), dz * (col.val + angle))))) =
    ∫ radial in start..(start + dx * rows), ∫ label in (0 : ℝ)..(dz * cols), field (radial, label) := by
  let part (col : Fin cols) (radial : ℝ) := ∫ angle in (0 : ℝ)..1,
    dz * field (radial, dz * (col.val + angle))
  have part_cont (col : Fin cols) : Continuous (part col) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry; fun_prop
  have all_parts (radial : ℝ) : ∑ col, part col radial =
      ∫ label in (0 : ℝ)..(dz * cols), field (radial, label) := by
    simpa only [zero_add, part] using partition_interval (field := fun label => field (radial, label))
      (by fun_prop) 0 dz cols
  have onecell (row : Fin rows) (col : Fin cols) : squareIntegral (fun time angle =>
      dx * (dz * field (start + dx * (row.val + time), dz * (col.val + angle)))) =
      ∫ time in (0 : ℝ)..1, dx * part col (start + dx * (row.val + time)) := by
    unfold squareIntegral part; simp_rw [intervalIntegral.integral_const_mul dx]
  have onerow (row : Fin rows) : (∑ col, ∫ time in (0 : ℝ)..1,
      dx * part col (start + dx * (row.val + time))) = ∫ time in (0 : ℝ)..1,
      dx * ∫ label in (0 : ℝ)..(dz * cols), field (start + dx * (row.val + time), label) := by
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_congr; intro time _
      simp only [← Finset.mul_sum, all_parts]
    · intro col _; apply Continuous.intervalIntegrable; fun_prop
  simp_rw [onecell, onerow]
  exact partition_interval (field := fun radial => ∫ label in (0 : ℝ)..(dz * cols), field (radial, label))
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun radial label => field (radial, label)) hf _ _) start dx rows

end Cartan.CylinderSquareIntegration
