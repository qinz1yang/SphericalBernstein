import Cartan.Lib.FoldedSourceEnergyStability

noncomputable section

open Set Real MeasureTheory

namespace Cartan.FoldedSourceEnergyIntegral

open Folded SharpContinuation FittedPhysicalEnergyBudget

def integral (dim : ℕ) (field : Field (Vec 4)) :=
  ∫⁻ beta in Ioo (0:ℝ) (π/2), ∫⁻ label in Ioo (0:ℝ) (π/6), ENNReal.ofReal (sourceLoad dim field beta label)

private theorem absorb {low high : ℝ} (lt : low < high) : low + (high-low)/4*2 ≤ high := by linarith

theorem fine_budget (moving : MovingData) (dim : ℕ) (dimension : 8 ≤ dim)
    (forceBound : compactForceBounds moving (parameter dim)) (tube : BufferedTube moving (parameter dim)) :
    FineCenters moving dim (fun rows _ => integral dim (roundSection moving rows) ≤ ENNReal.ofReal ((1/2^52 : ℝ)^2)) := by
  let target := (1/2^52 : ℝ)^2
  let fitted := roundSection moving (fittedRows moving (parameter dim))
  let budget := forcingEnergy moving (parameter dim)
  have fin : budget ≠ ⊤ := (forceBound.1.trans_le le_top).ne
  have small : budget.toReal < target := by
    have h := (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mpr forceBound.1
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  let error := (target-budget.toReal)/4
  have he : 0 < error := div_pos (sub_pos.mpr small) (by norm_num)
  obtain ⟨cutoff,pos,stable⟩ := FoldedSourceEnergyStability.fine_source_load moving dim dimension tube he
  refine ⟨cutoff,pos,?_⟩
  intro rows force ready
  let actual := roundSection moving rows
  have inc (beta label : ℝ) (inside : interior beta label) : ENNReal.ofReal (sourceLoad dim actual beta label) ≤
      ENNReal.ofReal (sourceLoad dim fitted beta label) + ENNReal.ofReal error := by
    have h := (abs_le.mp (stable rows force ready beta label inside)).2
    exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp h)).trans ENNReal.ofReal_add_le
  have angular : volume (Ioo (0:ℝ) (π/6)) ≤ 1 := by
    rw [Real.volume_Ioo,sub_zero,← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [pi_lt_four])
  have radial : volume (Ioo (0:ℝ) (π/2)) ≤ ENNReal.ofReal 2 := by
    rw [Real.volume_Ioo,sub_zero]; exact ENNReal.ofReal_le_ofReal (by linarith [pi_lt_four])
  let inner := fun beta => ∫⁻ label in Ioo (0:ℝ) (π/6), ENNReal.ofReal (sourceLoad dim fitted beta label)
  have first (beta : ℝ) (hb : beta ∈ Ioo (0:ℝ) (π/2)) : (∫⁻ label in Ioo (0:ℝ) (π/6), ENNReal.ofReal (sourceLoad dim actual beta label)) ≤
      inner beta + ENNReal.ofReal error := by
    calc _ ≤ ∫⁻ label in Ioo (0:ℝ) (π/6), ENNReal.ofReal (sourceLoad dim fitted beta label) + ENNReal.ofReal error :=
          setLIntegral_mono' measurableSet_Ioo fun label hl => inc beta label ⟨hb,hl⟩
      _ = inner beta + ENNReal.ofReal error * volume (Ioo (0:ℝ) (π/6)) := by rw [lintegral_add_right _ measurable_const,setLIntegral_const]
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (show 0 ≤ ENNReal.ofReal error by positivity) angular)
  calc integral dim actual ≤ (∫⁻ beta in Ioo (0:ℝ) (π/2), inner beta + ENNReal.ofReal error) := setLIntegral_mono' measurableSet_Ioo first
    _ = integral dim fitted + ENNReal.ofReal error * volume (Ioo (0:ℝ) (π/2)) := by rw [lintegral_add_right _ measurable_const,setLIntegral_const]; rfl
    _ ≤ budget + ENNReal.ofReal error * ENNReal.ofReal 2 := add_le_add (integrated_source_le dimension tube) (mul_le_mul_of_nonneg_left radial (by positivity))
    _ = ENNReal.ofReal (budget.toReal + error*2) := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal fin,ENNReal.ofReal_mul he.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (absorb small)

end Cartan.FoldedSourceEnergyIntegral
