import Cartan.Lib.FoldedEndpointAngularFrame

noncomputable section

open Set Real
open scoped ContDiff

namespace Cartan.FoldedCubicMeridianFrame

abbrev Plane := ℝ × ℝ

def strip : Set Plane := univ ×ˢ Icc (-1 : ℝ) 1

theorem strip_unique : UniqueDiffOn ℝ strip :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

def phase (label : ℝ) := sin (3 * label)

theorem phase_mem (time label : ℝ) : (time, phase label) ∈ strip :=
  ⟨mem_univ _, neg_one_le_sin _, sin_le_one _⟩

theorem exists_phase {value : ℝ} (inside : value ∈ Icc (-1 : ℝ) 1) :
    ∃ label ∈ SharpContinuation.labels, phase label = value := by
  refine ⟨arcsin value / 3, ⟨?_, ?_⟩, ?_⟩
  · linarith [neg_pi_div_two_le_arcsin value]
  · linarith [arcsin_le_pi_div_two value]
  · rw [phase, show 3 * (arcsin value / 3) = arcsin value by ring, sin_arcsin inside.1 inside.2]

def place (label : ℝ) (coeff : Vec 3) : Vec 3 :=
  !₂[cos label * coeff 0 - sin label * cos (3 * label) * coeff 1,
     sin label * coeff 0 + cos label * cos (3 * label) * coeff 1, coeff 2]

theorem place_smul (label scalar : ℝ) (coeff : Vec 3) :
    place label (scalar • coeff) = scalar • place label coeff := by
  ext index
  fin_cases index <;> simp [place] <;> ring

theorem place_add (label : ℝ) (first second : Vec 3) :
    place label (first + second) = place label first + place label second := by
  ext index
  fin_cases index <;> simp [place] <;> ring

def lengthSq (value : ℝ) (coeff : Vec 3) := coeff 0 ^ 2 + (1 - value ^ 2) * coeff 1 ^ 2 + coeff 2 ^ 2

theorem place_norm_sq (label : ℝ) (coeff : Vec 3) :
    ‖place label coeff‖ ^ 2 = lengthSq (phase label) coeff := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, place, lengthSq, phase]
  linear_combination (coeff 0 ^ 2 + cos (3 * label) ^ 2 * coeff 1 ^ 2) * sin_sq_add_cos_sq label +
    coeff 1 ^ 2 * sin_sq_add_cos_sq (3 * label)

def normalize (value : ℝ) (coeff : Vec 3) : Vec 3 := (√(lengthSq value coeff))⁻¹ • coeff

theorem place_normalize (label : ℝ) (coeff : Vec 3) :
    place label (normalize (phase label) coeff) = direction (place label coeff) := by
  rw [normalize, place_smul, ← place_norm_sq, sqrt_sq (norm_nonneg _), direction]

theorem normalize_smooth {field : Plane → Vec 3} (regular : ContDiffOn ℝ ∞ field strip)
    (positive : ∀ site ∈ strip, 0 < lengthSq site.2 (field site)) :
    ContDiffOn ℝ ∞ (fun site => normalize site.2 (field site)) strip := by
  have entries := (contDiffOn_piLp 2).mp regular
  have square : ContDiffOn ℝ ∞ (fun site : Plane => lengthSq site.2 (field site)) strip :=
    (((entries 0).pow 2).add ((contDiffOn_const.sub (contDiffOn_snd.pow 2)).mul ((entries 1).pow 2))).add
      ((entries 2).pow 2)
  intro site member
  exact (((square site member).sqrt (positive site member).ne').inv (sqrt_pos.mpr (positive site member)).ne').smul
    (regular site member)

theorem positive_of_direction {value : Vec 3} {label : ℝ} (unit : ‖direction (place label value)‖ = 1) :
    0 < lengthSq (phase label) value := by
  rw [← place_norm_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro zero
  simp [direction, zero] at unit

end Cartan.FoldedCubicMeridianFrame
