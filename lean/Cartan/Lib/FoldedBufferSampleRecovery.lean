import Cartan.Lib.FoldedBufferRadialRecovery
import Cartan.Lib.FoldedMeridianUndilation
import Cartan.Lib.FoldedGapSpectralRecovery

noncomputable section

namespace Cartan.FoldedBufferSampleRecovery

open Set FoldedSlice FoldedCenterPreparation FoldedSquareTube FoldedBufferRadialRecovery
  FoldedMeridianUndilation FoldedGapSpectralRecovery

def sourceSample (beta label : ℝ) : Vec 4 :=
  !₂[(sourceSection beta label) 0, (sourceSection beta label) 1, 0, 0]

theorem source_gap (beta label : ℝ) (index : Fin 3) :
    planeGap (sourceSample beta label) index = Real.sin beta * sourceGap label index := by
  fin_cases index <;> simp [planeGap, nonaxial, sourceSample, sourceSection, sourceGap, sliceGap, gap] <;> ring

theorem source_gap_nonneg {label : ℝ} (valid : label ∈ labels) (index : Fin 3) :
    0 ≤ sourceGap label index := by
  rcases FoldedSquareSourceGapBounds.sourceGap_control valid index with large | ⟨wall, _, _, bound⟩
  · linarith
  · exact (dist_nonneg (x := label) (y := wall)).trans bound

theorem physical_gap (param : ℝ) (point : Vec 4) (index : Fin 3) :
    planeGap (physical param point) index = ‖FoldedMeridianUndilation.stretch (√param)⁻¹ point‖⁻¹ * planeGap point index := by
  fin_cases index <;> simp [planeGap, nonaxial, physical, direction, sliceGap, gap,
    FoldedMeridianUndilation.stretch, PiLp.smul_apply] <;> ring

theorem normalized_gap (point : Vec 4) (index : Fin 3) :
    sliceGap (direction (nonaxial point)) index = ‖nonaxial point‖⁻¹ * planeGap point index := by
  fin_cases index <;> simp [planeGap, nonaxial, direction, sliceGap, gap, PiLp.smul_apply] <;> ring

theorem square_le_one {point : Vec 4} (unit : ‖point‖ = 1) : point 2 ^ 2 ≤ 1 := by
  have sum := norm4_sq point
  rw [unit] at sum
  linarith [sq_nonneg (point 0), sq_nonneg (point 1), sq_nonneg (point 3)]

theorem beta_zero_of_top {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {beta label : ℝ} (mem : beta ∈ angles) (valid : label ∈ labels)
    (top : sectionMap beta label 2 ^ 2 = 1) : beta = 0 := by
  apply same_beta buffer mem (show 0 ∈ angles from ⟨le_rfl, by positivity⟩) valid
  rw [top, (axial_ends buffer valid).1, one_pow]

theorem beta_end_of_axial_zero {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {beta label : ℝ} (mem : beta ∈ angles) (valid : label ∈ labels)
    (zero : sectionMap beta label 2 = 0) : beta = Real.pi / 2 := by
  apply same_beta buffer mem (show Real.pi / 2 ∈ angles from ⟨by positivity, le_rfl⟩) valid
  rw [zero, (axial_ends buffer valid).2]

theorem physical_gaps {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {param beta label : ℝ} (pos : 0 < param) (mem : beta ∈ angles) (valid : label ∈ labels)
    (unit : ‖sectionMap beta label‖ = 1) (index : Fin 3) :
    0 ≤ planeGap (physical param (sectionMap beta label)) index ∧
      (planeGap (physical param (sectionMap beta label)) index = 0 → planeGap (sourceSample beta label) index = 0) := by
  let point := sectionMap beta label
  change 0 ≤ planeGap (physical param point) index ∧ (_ → _)
  have weightPos : 0 < ‖FoldedMeridianUndilation.stretch (√param)⁻¹ point‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (stretch_ne_zero pos unit))
  rw [physical_gap, source_gap]
  change 0 ≤ _ ∧ (‖FoldedMeridianUndilation.stretch (√param)⁻¹ point‖⁻¹ * planeGap point index = 0 → _)
  by_cases top : point 2 ^ 2 = 1
  · have sum := norm4_sq point
    rw [unit, top] at sum
    have first : point 0 = 0 := by nlinarith [sq_nonneg (point 1), sq_nonneg (point 3)]
    have second : point 1 = 0 := by nlinarith [sq_nonneg (point 0), sq_nonneg (point 3)]
    have zGap : planeGap point index = 0 := by
      fin_cases index <;> simp [planeGap, nonaxial, sliceGap, gap, first, second]
    simp [zGap, beta_zero_of_top buffer mem valid top]
  · have small := lt_of_le_of_ne (square_le_one unit) top
    obtain ⟨lower, lowerPos, bounds⟩ := sample_gap_bound buffer mem valid small
    have bound := bounds index
    rw [normalized_gap] at bound
    change lower * sourceGap label index ≤ ‖nonaxial point‖⁻¹ * planeGap point index at bound
    have sourceNonneg := source_gap_nonneg valid index
    have nonzero : nonaxial point ≠ 0 := by
      intro zero
      have first : point 0 = 0 := congrArg (fun vec : Vec 3 => vec 0) zero
      have second : point 1 = 0 := congrArg (fun vec : Vec 3 => vec 1) zero
      have height : point 3 = 0 := congrArg (fun vec : Vec 3 => vec 2) zero
      have sum := norm4_sq point
      rw [unit, first, second, height] at sum
      linarith
    have normPos : 0 < ‖nonaxial point‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr nonzero)
    constructor
    · apply mul_nonneg weightPos.le
      by_contra! neg
      exact (mul_neg_of_pos_of_neg normPos neg).not_ge ((mul_nonneg lowerPos.le sourceNonneg).trans bound)
    · intro zero
      have gapZero := (mul_eq_zero.mp zero).resolve_left weightPos.ne'
      rw [gapZero, mul_zero] at bound
      have sourceZero : sourceGap label index = 0 := by
        by_contra h
        exact (mul_pos lowerPos (lt_of_le_of_ne sourceNonneg (Ne.symm h))).not_ge bound
      rw [sourceZero, mul_zero]

theorem parameters_of_sample_eq {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap)
    {first second left right : ℝ} (firstMem : first ∈ angles) (secondMem : second ∈ angles)
    (leftValid : left ∈ labels) (rightValid : right ∈ labels) (unit : ‖sectionMap first left‖ = 1)
    (eq : sectionMap first left = sectionMap second right) :
    first = second ∧ sourceSample first left = sourceSample second right := by
  have squareEq : sectionMap first left 2 ^ 2 = sectionMap second right 2 ^ 2 :=
    congrArg (fun point : Vec 4 => point 2 ^ 2) eq
  by_cases top : sectionMap first left 2 ^ 2 = 1
  · have leftZero := beta_zero_of_top buffer firstMem leftValid top
    have rightZero := beta_zero_of_top buffer secondMem rightValid (squareEq.symm.trans top)
    simp [leftZero, rightZero, sourceSample, sourceSection]
  · have small := lt_of_le_of_ne (square_le_one unit) top
    have sliceEq : sliceAtSquare sectionMap (sectionMap first left 2 ^ 2) left =
        sliceAtSquare sectionMap (sectionMap first left 2 ^ 2) right := by
      calc
        _ = direction (nonaxial (sectionMap first left)) := slice_at_sample buffer firstMem leftValid
        _ = direction (nonaxial (sectionMap second right)) := by rw [eq]
        _ = sliceAtSquare sectionMap (sectionMap second right 2 ^ 2) right :=
          (slice_at_sample buffer secondMem rightValid).symm
        _ = _ := by rw [squareEq]
    have labelEq := same_label buffer ⟨sq_nonneg _, small⟩ leftValid rightValid sliceEq
    subst right
    have betaEq := same_beta buffer firstMem secondMem leftValid squareEq
    exact ⟨betaEq, congrArg (fun beta => sourceSample beta left) betaEq⟩

end Cartan.FoldedBufferSampleRecovery
