import Cartan.Lib.FoldedSliceParity

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSlice

def targetLevel (logq : ℝ) := Real.exp (2 * logq) / (1 + Real.exp (2 * logq))

def root (data : MovingData) (param logq label : ℝ) :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | targetSq data param radial label = targetLevel logq}

theorem targetLevel_mem (logq : ℝ) : targetLevel logq ∈ Ioo (0 : ℝ) 1 := by
  have hp := Real.exp_pos (2 * logq)
  exact ⟨div_pos hp (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

theorem chart_all_labels (data : MovingData) {param : ℝ} (chart : closedChart data)
    (hp : geoParams param) (label : ℝ) {radial : ℝ} (hr : radial ∈ Icc (0 : ℝ) 1) :
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label) ^ 2)).2.1 ∧
    derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial < 0 := by
  let other := Real.arcsin |Real.sin (3 * label)| / 3
  have hm : other ∈ Icc (0 : ℝ) (Real.pi / 6) :=
    ⟨div_nonneg (Real.arcsin_nonneg.mpr (abs_nonneg _)) (by norm_num),
      by dsimp [other]; linarith [Real.arcsin_le_pi_div_two |Real.sin (3 * label)|]⟩
  have heq : Real.sin (3 * other) ^ 2 = Real.sin (3 * label) ^ 2 := by
    rw [show 3 * other = Real.arcsin |Real.sin (3 * label)| by dsimp [other]; ring,
      Real.sin_arcsin (by linarith [abs_nonneg (Real.sin (3 * label))])
        (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩), sq_abs]
  have hc := chart param hp other hm radial hr
  have hf : (fun arg => targetSq data param arg other) = (fun arg => targetSq data param arg label) :=
    funext fun arg => targetSq_congr_sine_sq data param arg heq
  exact ⟨heq ▸ hc.1, hf ▸ hc.2.2⟩

theorem targetSq_zero (data : MovingData) (param label : ℝ) : targetSq data param 0 label = 1 := by
  simp [targetSq, axialScale, normalAngle, seedAngle, native, baseFactors]

theorem targetSq_one (data : MovingData) (param label : ℝ) : targetSq data param 1 label = 0 := by
  simp [targetSq]

theorem root_spec (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : root data param logq label ∈ Ioo (0 : ℝ) 1 ∧
      targetSq data param (root data param logq label) label = targetLevel logq ∧
      ∀ radial ∈ Icc (0 : ℝ) 1, targetSq data param radial label = targetLevel logq →
        radial = root data param logq label := by
  let func := fun radial => targetSq data param radial label
  have hd (radial : ℝ) (hr : radial ∈ Icc (0 : ℝ) 1) : derivWithin func (Icc 0 1) radial < 0 :=
    (chart_all_labels data chart hp label hr).2
  have hc : ContinuousOn func (Icc (0 : ℝ) 1) := fun radial hr =>
    (differentiableWithinAt_of_derivWithin_ne_zero (hd radial hr).ne).continuousWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) hc (by
    intro radial hr
    rw [interior_Icc] at hr
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    exact hd radial ⟨hr.1.le, hr.2.le⟩)
  have hl := targetLevel_mem logq
  obtain ⟨value, hv, he⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc
    (show targetLevel logq ∈ Icc (func 1) (func 0) by simpa [func, targetSq_one, targetSq_zero] using
      (show targetLevel logq ∈ Icc (0 : ℝ) 1 from ⟨hl.1.le, hl.2.le⟩))
  have hun (arg : ℝ) (hm : arg ∈ Icc (0 : ℝ) 1) (eq : func arg = targetLevel logq) : arg = value :=
    ha.injOn hm hv (eq.trans he.symm)
  have hs : {arg ∈ Icc (0 : ℝ) 1 | func arg = targetLevel logq} = {value} := by
    ext arg
    exact ⟨fun h => hun arg h.1 h.2, fun h => by obtain rfl : arg = value := h; exact ⟨hv, he⟩⟩
  have hr : root data param logq label = value := by
    change sInf {arg ∈ Icc (0 : ℝ) 1 | func arg = targetLevel logq} = value
    rw [hs, csInf_singleton]
  rw [hr]
  refine ⟨⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, he, hun⟩
  · rintro rfl
    simpa [func, targetSq_zero] using he.trans_lt hl.2
  · rintro rfl
    simpa [func, targetSq_one] using hl.1.trans_le he.ge

end Cartan.FoldedSlice
