import Cartan.Lib.FoldedSquareTubeStability
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

open Set Filter Topology

namespace Cartan.FittedSquareLevels

open Folded FoldedSlice FoldedSquareTube FoldedCenterPreparation

def betaAt (radial : ℝ) := Real.arcsin (√radial)

def squareRoot (data : MovingData) (param square label : ℝ) :=
  sInf {radial ∈ Icc (0 : ℝ) 1 | targetSq data param radial label = square}

theorem fitted_compact (data : MovingData) (param beta label : ℝ) :
    roundSection data (fittedRows data param) beta label = compactPoint data param beta label := by
  rw [compactPoint_eq]
  simp only [roundSection, fittedRows, normalAngle, fitControl_real, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.ofReal_re]

theorem sin_betaAt {radial : ℝ} (mem : radial ∈ Icc (0 : ℝ) 1) :
    Real.sin (betaAt radial) = √radial :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg radial]) (Real.sqrt_le_one.mpr mem.2)

theorem compact_axial_sq (data : MovingData) (param label : ℝ) {radial : ℝ}
    (mem : radial ∈ Icc (0 : ℝ) 1) :
    (compactPoint data param (betaAt radial) label 2)^2 = targetSq data param radial label := by
  have hs := sin_betaAt mem
  have hsq : Real.sin (betaAt radial)^2 = radial := hs ▸ Real.sq_sqrt mem.1
  rw [compactPoint_axial data param _ _ (hs ▸ Real.sqrt_nonneg _), mul_pow, hsq, targetSq]
  congr 1
  linarith [Real.sin_sq_add_cos_sq (betaAt radial)]

theorem fitted_at_root (data : MovingData) (param square label : ℝ) :
    fittedPoints data param square label = direction (nonaxial (compactPoint data param
      (betaAt (squareRoot data param square label)) label)) := by
  have hset : {radial ∈ Icc (0 : ℝ) 1 | (compactPoint data param (betaAt radial) label 2)^2 = square} =
      {radial ∈ Icc (0 : ℝ) 1 | targetSq data param radial label = square} := by
    ext radial
    exact and_congr_right fun mem => by rw [compact_axial_sq data param label mem]
  simp only [fittedPoints, sliceAtSquare, fitted_compact]
  change direction (nonaxial (compactPoint data param (betaAt (sInf _)) label)) = _
  exact congrArg (fun levels : Set ℝ => direction (nonaxial (compactPoint data param
    (betaAt (sInf levels)) label))) hset

theorem fitted_at_log (data : MovingData) (param logq : ℝ) :
    fittedPoints data param (targetLevel logq) = angularSlice data param logq :=
  funext fun label => fitted_at_root data param (targetLevel logq) label

theorem exists_log {square : ℝ} (mem : square ∈ Ioo (0 : ℝ) 1) :
    ∃ logq, targetLevel logq = square := by
  refine ⟨Real.log (square / (1-square)) / 2, ?_⟩
  rw [targetLevel, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (div_pos mem.1 (sub_pos.mpr mem.2))]
  field_simp [sub_ne_zero.mpr mem.2.ne']
  ring

theorem axial_congr (data : MovingData) (param radial : ℝ) {first second : ℝ}
    (equal : Real.sin (3*first)^2 = Real.sin (3*second)^2) :
    axialScale data param radial first = axialScale data param radial second := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with same | negated
  · simp [axialScale, same]
  · simp [axialScale, negated, normalAngle_neg]

theorem radial_facts {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (label : ℝ) {radial : ℝ} (mem : radial ∈ Icc (0 : ℝ) 1) :
    0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3*label)^2)).2.1 ∧
    0 < axialScale data param radial label ∧
    derivWithin (fun arg => targetSq data param arg label) (Icc 0 1) radial < 0 := by
  let other := Real.arcsin |Real.sin (3*label)| / 3
  have hm : other ∈ Icc (0 : ℝ) (Real.pi / 6) :=
    ⟨div_nonneg (Real.arcsin_nonneg.mpr (abs_nonneg _)) (by norm_num),
      by dsimp [other]; linarith [Real.arcsin_le_pi_div_two |Real.sin (3*label)|]⟩
  have he : Real.sin (3*other)^2 = Real.sin (3*label)^2 := by
    rw [show 3*other = Real.arcsin |Real.sin (3*label)| by dsimp [other]; ring,
      Real.sin_arcsin (by linarith [abs_nonneg (Real.sin (3*label))])
        (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩), sq_abs]
  have h := tube.radial other hm radial mem
  have hf : (fun arg => targetSq data param arg other) = (fun arg => targetSq data param arg label) :=
    funext fun arg => targetSq_congr_sine_sq data param arg he
  exact ⟨he ▸ h.1, axial_congr data param radial he ▸ h.2.1, hf ▸ h.2.2⟩

theorem squareRoot_spec {data : MovingData} {param square : ℝ} (tube : BufferedTube data param)
    (mem : square ∈ Ico (0 : ℝ) 1) (label : ℝ) :
    squareRoot data param square label ∈ Ioc (0 : ℝ) 1 ∧
    targetSq data param (squareRoot data param square label) label = square ∧
    ∀ radial ∈ Icc (0 : ℝ) 1, targetSq data param radial label = square →
      radial = squareRoot data param square label := by
  let func := fun radial => targetSq data param radial label
  have hd (radial : ℝ) (hr : radial ∈ Icc (0 : ℝ) 1) : derivWithin func (Icc 0 1) radial < 0 :=
    (radial_facts tube label hr).2.2
  have hc : ContinuousOn func (Icc (0 : ℝ) 1) := fun radial hr =>
    (differentiableWithinAt_of_derivWithin_ne_zero (hd radial hr).ne).continuousWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) hc (by
    intro radial hr
    rw [interior_Icc] at hr
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    exact hd radial (Ioo_subset_Icc_self hr))
  obtain ⟨value, hv, he⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc
    (show square ∈ Icc (func 1) (func 0) by simpa only [func, targetSq_one, targetSq_zero] using
      (show square ∈ Icc (0 : ℝ) 1 from ⟨mem.1, mem.2.le⟩))
  have hu (arg : ℝ) (hm : arg ∈ Icc (0 : ℝ) 1) (eq : func arg = square) := ha.injOn hm hv (eq.trans he.symm)
  have hs : {arg ∈ Icc (0 : ℝ) 1 | func arg = square} = {value} := by
    ext arg
    exact ⟨fun h => hu arg h.1 h.2, fun h => by obtain rfl : arg = value := h; exact ⟨hv, he⟩⟩
  have hr : squareRoot data param square label = value := by
    change sInf {arg ∈ Icc (0 : ℝ) 1 | func arg = square} = value
    rw [hs, csInf_singleton]
  rw [hr]
  refine ⟨⟨lt_of_le_of_ne hv.1 ?_, hv.2⟩, he, hu⟩
  rintro rfl
  simpa [func, targetSq_zero] using he.trans_lt mem.2

theorem fitted_unit {data : MovingData} {param square : ℝ} (tube : BufferedTube data param)
    (mem : square ∈ Ico (0 : ℝ) 1) (label : ℝ) : ‖fittedPoints data param square label‖ = 1 := by
  let radial := squareRoot data param square label
  let beta := betaAt radial
  let point := compactPoint data param beta label
  have hr := squareRoot_spec tube mem label
  have hm : radial ∈ Icc (0:ℝ) 1 := ⟨hr.1.1.le, hr.1.2⟩
  have hs : Real.sin beta ^ 2 = radial := by rw [show Real.sin beta = _ from sin_betaAt hm, Real.sq_sqrt hm.1]
  have hn : baseNormal data.base beta label ≠ 0 := by
    have h := baseNormal_norm_sq data.base beta label
    rw [hs] at h
    intro hz
    have pos := (radial_facts tube label hm).1
    rw [← h, hz] at pos
    simp at pos
  have unit : ‖point‖ = 1 := compactPoint_norm data param beta label hn
  have he : point 2 ^ 2 = square := (compact_axial_sq data param label hm).trans hr.2.1
  rw [fitted_at_root]
  apply norm_smul_inv_norm (𝕜 := ℝ)
  intro hz
  have zero (slot : Fin 3) := congrArg (fun vec : Vec 3 => vec slot) hz
  have h0 : point 0 = 0 := zero 0
  have h1 : point 1 = 0 := zero 1
  have h3 : point 3 = 0 := zero 2
  have sum := norm4_sq point
  rw [unit, h0, h1, h3, he] at sum
  linarith [mem.2]

theorem fitted_reflect (data : MovingData) (param square label : ℝ) :
    fittedPoints data param square (-label) = !₂[fittedPoints data param square label 0,
      -fittedPoints data param square label 1, -fittedPoints data param square label 2] := by
  have he (radial : ℝ) := targetSq_congr_sine_sq data param radial (label := -label) (other := label) (by simp)
  have hs : squareRoot data param square (-label) = squareRoot data param square label := by simp only [squareRoot, he]
  let point := compactPoint data param (betaAt (squareRoot data param square label)) label
  have hn : ‖nonaxial (flip4 point)‖ = ‖nonaxial point‖ := by
    simp [nonaxial, flip4, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp only [fitted_at_root, hs, compactPoint_neg_label]
  change direction (nonaxial (flip4 point)) = !₂[(direction (nonaxial point)) 0,
    -(direction (nonaxial point)) 1, -(direction (nonaxial point)) 2]
  simp only [direction, hn]
  ext index; fin_cases index <;> simp [nonaxial, flip4, PiLp.smul_apply]

end Cartan.FittedSquareLevels
