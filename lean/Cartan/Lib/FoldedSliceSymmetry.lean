import Cartan.Lib.FoldedSliceFrame
import Cartan.Lib.FoldedSliceRadial

noncomputable section

open Set

namespace Cartan.FoldedSlice

def flip4 (vec : Vec 4) : Vec 4 := !₂[vec 0, -vec 1, vec 2, -vec 3]

def nonaxial (vec : Vec 4) : Vec 3 := !₂[vec 0, vec 1, vec 3]

private theorem flip_norm (vec : Vec 4) : ‖flip4 vec‖ = ‖vec‖ := by
  have h : ‖flip4 vec‖ ^ 2 = ‖vec‖ ^ 2 := by simp [norm4_sq, flip4]
  nlinarith [norm_nonneg (flip4 vec), norm_nonneg vec]

private theorem direction_flip (vec : Vec 4) : direction (flip4 vec) = flip4 (direction vec) := by
  simp only [direction, flip_norm]
  ext index; fin_cases index <;> simp [flip4, PiLp.smul_apply]

private theorem direction_neg {dim : ℕ} (vec : Vec dim) : direction (-vec) = -direction vec := by
  simp [direction]

private theorem rotate_flip (angle : ℝ) (vec : Vec 4) :
    rotateSection (-angle) (flip4 vec) = flip4 (rotateSection angle vec) := by
  ext index; fin_cases index <;> simp [rotateSection, flip4] <;> ring

private theorem rotate_neg_vec (angle : ℝ) (vec : Vec 4) :
    rotateSection angle (-vec) = -rotateSection angle vec := by
  ext index; fin_cases index <;> simp [rotateSection, PiLp.neg_apply] <;> ring

private theorem baseRay_neg_label (base : FoldedBase) (beta label : ℝ) :
    baseRay base beta (-label) = flip4 (baseRay base beta label) := by
  ext index; fin_cases index <;> simp [baseRay, rayVec, flip4]

private theorem baseNormal_neg_label (base : FoldedBase) (beta label : ℝ) :
    baseNormal base beta (-label) = -flip4 (baseNormal base beta label) := by
  ext index; fin_cases index <;> simp [baseNormal, normalVec, flip4, PiLp.neg_apply] <;> ring

theorem compactPoint_neg_label (data : MovingData) (param beta label : ℝ) :
    compactPoint data param beta (-label) = flip4 (compactPoint data param beta label) := by
  have ha : rotAngle data.base beta (-label) = -rotAngle data.base beta label := by
    simp [rotAngle]; ring
  simp only [compactPoint_eq, frame_eq, mul_neg, Real.sin_neg, normalAngle_neg, Complex.neg_re,
    Real.cos_neg, baseRay_neg_label, baseNormal_neg_label, ha, direction_neg, direction_flip,
    rotate_neg_vec, rotate_flip, neg_smul, smul_neg, neg_neg]
  ext index; fin_cases index <;> simp [flip4, PiLp.smul_apply, PiLp.add_apply] <;> ring

theorem angularSlice_neg (data : MovingData) (param logq label : ℝ) :
    angularSlice data param logq (-label) = !₂[angularSlice data param logq label 0,
      -angularSlice data param logq label 1, -angularSlice data param logq label 2] := by
  let vec := compactPoint data param (sourceBeta data param logq label) label
  have hn (vec : Vec 4) : ‖nonaxial (flip4 vec)‖ = ‖nonaxial vec‖ := by
    simp [nonaxial, flip4, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp only [angularSlice, sourceBeta_neg, compactPoint_neg_label]
  change direction (nonaxial (flip4 vec)) = !₂[(direction (nonaxial vec)) 0,
    -(direction (nonaxial vec)) 1, -(direction (nonaxial vec)) 2]
  simp only [direction, hn]
  ext index; fin_cases index <;> simp [nonaxial, flip4, PiLp.smul_apply]

theorem source_sin (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : Real.sin (sourceBeta data param logq label) = √(root data param logq label) := by
  have hr := (root_spec data chart hp logq label).1
  apply Real.sin_arcsin (by linarith [Real.sqrt_nonneg (root data param logq label)])
    ((Real.sqrt_le_one).mpr hr.2.le)

theorem source_sin_sq (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : Real.sin (sourceBeta data param logq label) ^ 2 = root data param logq label := by
  rw [source_sin data chart hp, Real.sq_sqrt (root_spec data chart hp logq label).1.1.le]

theorem sourceNormal_ne_zero (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : baseNormal data.base (sourceBeta data param logq label) label ≠ 0 := by
  have he := baseNormal_norm_sq data.base (sourceBeta data param logq label) label
  rw [source_sin_sq data chart hp] at he
  have hr := (root_spec data chart hp logq label).1
  have hpos := (chart_all_labels data chart hp label ⟨hr.1.le, hr.2.le⟩).1
  rintro hz; rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at he
  exact hpos.ne he

theorem nonaxial_source_ne_zero (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : nonaxial (compactPoint data param (sourceBeta data param logq label) label) ≠ 0 := by
  let beta := sourceBeta data param logq label
  let point := compactPoint data param beta label
  have unit : ‖point‖ = 1 := compactPoint_norm data param beta label (sourceNormal_ne_zero data chart hp logq label)
  have he : point 2 ^ 2 = targetLevel logq := by
    have hn : 0 ≤ Real.sin beta := by dsimp [beta]; rw [source_sin data chart hp]; positivity
    rw [show point 2 = _ from compactPoint_axial data param beta label hn, mul_pow,
      show Real.cos beta ^ 2 = 1 - Real.sin beta ^ 2 by linarith [Real.sin_sq_add_cos_sq beta]]
    change targetSq data param (Real.sin beta ^ 2) label = _
    rw [show Real.sin beta ^ 2 = _ from source_sin_sq data chart hp logq label]
    exact (root_spec data chart hp logq label).2.1
  intro hz
  have hzero (slot : Fin 3) := congrArg (fun vec : Vec 3 => vec slot) hz
  have h0 : point 0 = 0 := hzero 0
  have h1 : point 1 = 0 := hzero 1
  have h3 : point 3 = 0 := hzero 2
  have sum := norm4_sq point
  rw [unit, h0, h1, h3, he] at sum
  linarith [(targetLevel_mem logq).2]

theorem angularSlice_unit (data : MovingData) {param : ℝ} (chart : closedChart data) (hp : geoParams param)
    (logq label : ℝ) : ‖angularSlice data param logq label‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (nonaxial_source_ne_zero data chart hp logq label)

end Cartan.FoldedSlice
